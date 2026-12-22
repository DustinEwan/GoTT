package leanlower

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"sort"
)

// Schema identifies the deterministic lowering metadata format.
const Schema = "gottt.leanlower.v1"

const (
	TypesModuleName         = "GoTTGenerated.Types"
	ImplementationModule    = "GoTTGenerated.Implementation"
	TypesNamespace          = "GoTTGenerated.Types"
	ImplementationNamespace = "GoTTGenerated.Implementation"
)

// Module is one generated Lean source module.
type Module struct {
	Name   string `json:"name"`
	Source string `json:"-"`
	SHA256 string `json:"sha256"`
}

// InputField describes one field of the generated single-input structure for
// the entry function. ParamIndex is the index in gosem.Function.Params.
type InputField struct {
	ParamIndex int    `json:"paramIndex"`
	ParamName  string `json:"paramName"`
	FieldName  string `json:"fieldName"`
	Type       string `json:"type"`
	Receiver   bool   `json:"receiver,omitempty"`
}

// Metadata is the deterministic public description of a lowering result. It
// intentionally contains no timestamps, absolute paths, or caller proof input.
type Metadata struct {
	Schema                     string            `json:"schema"`
	SourceModuleHash           string            `json:"sourceModuleHash"`
	Entry                      string            `json:"entry"`
	EntryName                  string            `json:"entryName"`
	InputType                  string            `json:"inputType"`
	InputTypeName              string            `json:"inputTypeName"`
	InputFields                []InputField      `json:"inputFields"`
	ResultType                 string            `json:"resultType"`
	FunctionNames              map[string]string `json:"functionNames"`
	TypeNames                  map[string]string `json:"typeNames"`
	TypesSourceSHA256          string            `json:"typesSourceSha256"`
	ImplementationSourceSHA256 string            `json:"implementationSourceSha256"`
}

// CanonicalBytes returns deterministic JSON for Metadata.
func (m *Metadata) CanonicalBytes() ([]byte, error) {
	if m == nil {
		return nil, fmt.Errorf("leanlower: nil metadata")
	}
	copyMeta := *m
	copyMeta.InputFields = append([]InputField(nil), m.InputFields...)
	if m.FunctionNames != nil {
		copyMeta.FunctionNames = make(map[string]string, len(m.FunctionNames))
		for k, v := range m.FunctionNames {
			copyMeta.FunctionNames[k] = v
		}
	}
	if m.TypeNames != nil {
		copyMeta.TypeNames = make(map[string]string, len(m.TypeNames))
		for k, v := range m.TypeNames {
			copyMeta.TypeNames[k] = v
		}
	}
	return json.Marshal(&copyMeta)
}

// Hash returns the lower-case SHA-256 of CanonicalBytes.
func (m *Metadata) Hash() (string, error) {
	data, err := m.CanonicalBytes()
	if err != nil {
		return "", err
	}
	sum := sha256.Sum256(data)
	return hex.EncodeToString(sum[:]), nil
}

// Result is the deterministic output of Lower.
type Result struct {
	Types          Module       `json:"types"`
	Implementation Module       `json:"implementation"`
	Entry          string       `json:"entry"`
	EntryName      string       `json:"entryName"`
	InputType      string       `json:"inputType"`
	InputTypeName  string       `json:"inputTypeName"`
	InputFields    []InputField `json:"inputFields"`
	ResultType     string       `json:"resultType"`
	Metadata       Metadata     `json:"metadata"`
}

// Modules returns the generated modules in deterministic order.
func (r *Result) Modules() []Module {
	if r == nil {
		return nil
	}
	return []Module{r.Types, r.Implementation}
}

// SortedFunctionIDs returns function source IDs in sorted order for
// deterministic reporting.
func (r *Result) SortedFunctionIDs() []string {
	if r == nil {
		return nil
	}
	out := make([]string, 0, len(r.Metadata.FunctionNames))
	for id := range r.Metadata.FunctionNames {
		out = append(out, id)
	}
	sort.Strings(out)
	return out
}
