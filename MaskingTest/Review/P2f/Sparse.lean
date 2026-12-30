/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.Joint
import Masking.Tools.FastCheck.Decide

/-! Evaluate the sparse three-share tree at its full order. -/

open Masking Masking.PINIConv

#guard (sparseRecA2B 3 1).randCount == 12
#guard !fastIsSNI (sparseRecA2B 3 1) 2
