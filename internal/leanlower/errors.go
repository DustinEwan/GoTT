// Package leanlower deterministically lowers a gosem semantic module into
// Lean 4 source for the provisional GoTT runtime and generated modules.
package leanlower

import (
	"errors"
	"fmt"

	"github.com/DustinEwan/GoTT/internal/gosem"
)

// ErrUnsupported is wrapped by every rejection of an unsupported or malformed
// semantic module.
var ErrUnsupported = errors.New("leanlower: unsupported semantic module")

func unsupportedf(format string, args ...any) error {
	return fmt.Errorf("%w: %s", ErrUnsupported, fmt.Sprintf(format, args...))
}

func wrapGosem(err error) error {
	if err == nil {
		return nil
	}
	if errors.Is(err, gosem.ErrUnsupported) {
		return fmt.Errorf("%w: %v", ErrUnsupported, err)
	}
	return err
}
