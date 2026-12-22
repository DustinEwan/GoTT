/-
Exact bounded signed int64 entrypoint:
`GoTT.RestartCap.Implementation (arg0 : Int) : Bool`, with `restarts` in
`[-9223372036854775808, 9223372036854775807]`.
The implementation bytes are supplied by the ephemeral generated manifest.
This file is GoTT-owned and has no imports.
-/

def GoTT.RestartCap.Specification (restarts : Int) : Bool :=
  if restarts < (3 : Int) then false else true

theorem GoTT.RestartCap.RestartCapReachedMatchesSpecification
    (restarts : Int)
    (_lowerBound : -(9223372036854775808 : Int) ≤ restarts)
    (_upperBound : restarts ≤ 9223372036854775807) :
    GoTT.RestartCap.Implementation restarts = GoTT.RestartCap.Specification restarts := by
  by_cases h : restarts < 3
  · simp [GoTT.RestartCap.Implementation, GoTT.RestartCap.Specification, h]
  · simp [GoTT.RestartCap.Implementation, GoTT.RestartCap.Specification, h]
    omega
