package todo

func Next(done, toggle bool) bool {
	if toggle {
		return !done
	}
	return done
}

func Reset(done, reset bool) bool {
	if reset {
		return false
	}
	return done
}
