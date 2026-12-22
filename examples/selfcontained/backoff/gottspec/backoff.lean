/-
Exact bounded signed int64 entrypoint:
`GoTT.Backoff.Implementation (arg0 : Int) : Bool`, with `attempts` in
`[-9223372036854775808, 9223372036854775807]`.
The implementation bytes are supplied by the ephemeral generated manifest.
This file is GoTT-owned and has no imports.
-/

def GoTT.Backoff.Specification (attempts : Int) : Bool :=
  if attempts < (5 : Int) then false else true

theorem GoTT.Backoff.BackoffReadyMatchesSpecification
    (attempts : Int)
    (_lowerBound : -(9223372036854775808 : Int) ≤ attempts)
    (_upperBound : attempts ≤ 9223372036854775807) :
    GoTT.Backoff.Implementation attempts = GoTT.Backoff.Specification attempts := by
  by_cases h : attempts < 5
  · simp [GoTT.Backoff.Implementation, GoTT.Backoff.Specification, h]
  · simp [GoTT.Backoff.Implementation, GoTT.Backoff.Specification, h]
    omega
