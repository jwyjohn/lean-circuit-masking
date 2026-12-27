import Lake
open Lake DSL

package masking where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require cslib from git
  "https://github.com/leanprover/cslib.git" @ "v4.37.1"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"

/-- The library. -/
@[default_target]
lean_lib Masking

/-- Checks by evaluation. See `MaskingTest.lean`. -/
lean_lib MaskingTest

/-- The axiom audit: `lake exe audit`. -/
lean_exe audit where
  root := `Audit
  supportInterpreter := true
