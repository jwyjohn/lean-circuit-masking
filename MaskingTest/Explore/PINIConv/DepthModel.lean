/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.ExactDepth

/-!
# Direct recurrences for comparison with circuit depths

For row i of an ISW product, column j below i enters with n - 1 - j
XORs left in the fold. The two cross terms pass through two and one
XORs respectively before they enter the fold.
-/

namespace Masking.PINIConv.DepthModel

private def up (d : ℕ) (x : List ℕ) := x.map (· + d)

private def xor (x y : List ℕ) := up 1 (List.zipWith max x y)

private def mul (x y : List ℕ) :=
  let n := x.length
  (List.range n).map fun i =>
    (List.range i).foldl (fun a j =>
      max a (max (max x[j]! y[i]! + 3) (max x[i]! y[j]! + 2) + (n - 1 - j)))
      (max x[i]! y[i]! + n)

private def addPrefix (pairwise : Bool) (r : ℕ) (x y : List ℕ) :=
  let p := xor x y
  let g := mul x y
  let gen := fun a b => xor b (mul a (up 1 b))
  let result := (List.range (r - 1)).foldl (fun (ab : List ℕ × List ℕ) _ =>
    let fresh := if pairwise then up x.length ab.1
      else mul (up 1 ab.1) (List.replicate x.length 1)
    (mul ab.1 fresh, gen ab.1 ab.2)) (p,g)
  xor p (up 1 (gen result.1 result.2))

private def tree (pairwise direct : Bool) (r n : ℕ) : List ℕ :=
  if _ : 2 ≤ n then
    let a := n / 2
    let b := n - a
    let x := tree pairwise direct r a
    let y := tree pairwise direct r b
    let u := up (n - 1) (x ++ List.replicate b 1)
    let v := if direct then List.replicate a 1 ++ y else up (n - 1) (y ++ List.replicate a 1)
    addPrefix pairwise r u v
  else List.replicate n 0
termination_by n
decreasing_by all_goals omega

private def chain (n : ℕ) (add : List ℕ → List ℕ → List ℕ) :=
  let s := List.replicate (n - 1) 2 ++ [n - 1]
  (List.range (n - 1)).foldl (fun a _ => add a s) s

private def top (x : List ℕ) := x.foldr max 0

private def carry (n k : ℕ) :=
  let s := List.replicate (n - 1) 2 ++ [n - 1]
  let (out, peak) := (List.range (n - 1)).foldl (fun (state : List ℕ × ℕ) _ =>
    let a := xor state.1 s
    let w := mul state.1 s
    let u := (List.range (k - 1)).foldl (fun v _ =>
      up 1 (xor (mul v a) w)) (List.replicate n 1)
    (xor a u, max state.2 (top w))) (s, 1)
  max peak (top out)

/-- Compare both weights. The unit column uses the row vectors and the nonlinear column
uses only the round count and tree height. -/
def predicted (n k : ℕ) : List (ℕ × ℕ) :=
  let r := ksRounds k
  let a := max (r + 1) (2 * r - 1)
  let h := Nat.clog 2 n
  [(top (tree false false r n), a * h),
   (top (tree true false r n), (r + 1) * h),
   (top (tree true true r n), (r + 1) * h),
   (max 1 (top (chain n (addPrefix false r))), a * (n - 1)),
   (carry n k, if n < 2 then 0 else max 1 ((k - 1) * (n - 1)))]

end Masking.PINIConv.DepthModel
