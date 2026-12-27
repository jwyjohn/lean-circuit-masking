/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Circuits
import MaskingTest.Security

/-!
# Checks by evaluation

The files in `MaskingTest` examine the definitions of the library with `#guard`.
The compiler evaluates each check. A check is not a proof in the kernel.
Thus these files are not part of the library `Masking`, and no theorem uses them.

* `MaskingTest.Circuits`: the build flags, the gate counts and the outputs of the circuits.
* `MaskingTest.Security`: the security notions on very small gadgets.
* `MaskingTest.Slow`: more security checks. This file is not a part of the default build
  because it needs approximately ten minutes. Use `lake build MaskingTest.Slow`.
-/
