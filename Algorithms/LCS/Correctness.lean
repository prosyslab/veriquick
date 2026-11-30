/-!
# Longest common subsequence specification

A subsequence keeps some elements of a list in their original order, which is
exactly `List.Sublist`.
-/

namespace Algorithms.LCS.Correctness

/-- `zs` is a subsequence of both `xs` and `ys`. -/
def CommonSubseq (xs ys zs : List Nat) : Prop :=
  zs.Sublist xs ∧ zs.Sublist ys

/-- `zs` is a common subsequence that is at least as long as every other one. -/
def IsLCS (xs ys zs : List Nat) : Prop :=
  CommonSubseq xs ys zs ∧ ∀ ws, CommonSubseq xs ys ws → ws.length ≤ zs.length

/-- Return a longest common subsequence itself, not only its length. -/
def Correct (impl : List Nat → List Nat → List Nat) : Prop :=
  ∀ xs ys, IsLCS xs ys (impl xs ys)

end Algorithms.LCS.Correctness
