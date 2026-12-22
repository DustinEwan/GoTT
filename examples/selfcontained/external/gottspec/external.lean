/-
Exact bounded signed int64 entrypoint:
`GoTT.External.Implementation (arg0 : Int) : Bool`, with `value` in
`[-9223372036854775808, 9223372036854775807]`.
The implementation bytes are supplied by the ephemeral generated manifest.
This file is owned by examples/selfcontained/external and has no imports.
-/

def GoTT.External.Specification (value : Int) : Bool :=
  if value < (11 : Int) then false else true

theorem GoTT.External.ExternalThresholdReachedMatchesSpecification
    (value : Int)
    (_lowerBound : -(9223372036854775808 : Int) ≤ value)
    (_upperBound : value ≤ 9223372036854775807) :
    GoTT.External.Implementation value = GoTT.External.Specification value := by
  by_cases h : value < 11
  · simp [GoTT.External.Implementation, GoTT.External.Specification, h]
  · simp [GoTT.External.Implementation, GoTT.External.Specification, h]
    omega
