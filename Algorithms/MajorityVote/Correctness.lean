/-!
A majority element of a list occurs at more than half of its positions.
A list has at most one majority element and may have none, as `[]` and
`[1, 2]` show.
-/

namespace Algorithms.MajorityVote.Correctness

/-- `m` occurs at more than half of the positions of `xs`. -/
def IsMajority (xs : List Nat) (m : Nat) : Prop :=
  xs.length < 2 * xs.count m

/-- Return `some m` exactly when `m` is the majority element. Hence the result
is `none` exactly when the list has no majority element. -/
def Correct (impl : List Nat → Option Nat) : Prop :=
  ∀ xs m, impl xs = some m ↔ IsMajority xs m

end Algorithms.MajorityVote.Correctness
