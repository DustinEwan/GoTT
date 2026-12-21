package main

import (
	"os"

	"github.com/DustinEwan/GoTT/examples/todo"
)

func main() {
	if err := todo.Run(os.Args[1:], os.Stdout, os.Stderr); err != nil {
		os.Exit(1)
	}
}
