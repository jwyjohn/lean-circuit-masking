import Masking.Explore.PINILimits.Overflow

/-! Test the decoded fifth bit on the sixteen inputs with a variable second
bit in one word and variable third bits in all words. -/

namespace MaskingTest.PINILimits.Fifth

private abbrev W := BitVec 5

private def samples : List (W × W × W) := do
  let v ← [0,2]
  let a ← [0,4]
  let b ← [0,4]
  let c ← [0,4]
  return (1+v+a,1+b,c)

private def features (x : W × W × W) : List Bool :=
  let (a,b,c) := x
  let bits (u : W) := (List.range 5).map u.getLsbD
  bits a ++ bits b ++ bits c ++ ((List.range 4).map (a+b+c).getLsbD) ++
    [((a &&& b) ^^^ (b &&& c) ^^^ (c &&& a)).getLsbD 1]

#guard samples.length == 16
#guard samples.countP (fun (a,b,c) => (a+b+c).getLsbD 4) == 1
#guard (List.range 20).all fun i => (List.range 20).all fun j =>
  (samples.countP fun x => (features x)[i]! && (features x)[j]!) % 2 == 0

end MaskingTest.PINILimits.Fifth
