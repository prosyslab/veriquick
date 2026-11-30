import VeriQuick.Complexity

/-! # Longest common subsequence complexity specification -/

open VeriQuick.TimeM
open VeriQuick.Complexity

namespace Algorithms.LCS.Complexity

/-- Quadratic in `n = xs.length + ys.length`, the size of the input pair.
The sharper `O(xs.length * ys.length)` bound is `lcs_timed_bound` in `Impl`. -/
def Bound (n : Nat) : Nat := n ^ 2

/-- The two inputs are measured together as a pair. -/
def complexity (impl : List Nat → List Nat → TimeM (List Nat)) : Prop :=
  Asymptotic (fun input : List Nat × List Nat => impl input.1 input.2) (.some Bound)

end Algorithms.LCS.Complexity
