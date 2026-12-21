package calls

func Inner(value bool) bool { return !value }

func Outer(value bool) bool { return Inner(!value) }
