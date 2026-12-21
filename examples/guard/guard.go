package guard

func Allow(active, pending bool) bool {
	if pending {
		return false
	}
	return active
}
