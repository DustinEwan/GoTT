package gosem

import "fmt"

func unsupportedf(pos SourcePos, format string, args ...any) error {
	msg := fmt.Sprintf(format, args...)
	if pos.File != "" || pos.Line != 0 {
		return fmt.Errorf("%w at %s:%d:%d: %s", ErrUnsupported, pos.File, pos.Line, pos.Column, msg)
	}
	return fmt.Errorf("%w: %s", ErrUnsupported, msg)
}
