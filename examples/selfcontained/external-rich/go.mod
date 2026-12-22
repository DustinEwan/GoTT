module example.com/gott-external-rich

go 1.26.8

require github.com/DustinEwan/GoTT v0.0.0

require (
	golang.org/x/mod v0.42.0 // indirect
	golang.org/x/sync v0.24.0 // indirect
	golang.org/x/tools v0.52.0 // indirect
)

replace github.com/DustinEwan/GoTT => ../../..
