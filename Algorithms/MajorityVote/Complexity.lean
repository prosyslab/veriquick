import VeriQuick.Complexity

/-! # Majority vote complexity specification -/

open VeriQuick.TimeM
open VeriQuick.Complexity

namespace Algorithms.MajorityVote.Complexity

/-- Linear in the number of votes. -/
def Bound (n : Nat) : Nat := n

/-- Linear cost in the length of the list. -/
def complexity (impl : List Nat → TimeM (Option Nat)) : Prop :=
  Asymptotic impl (.some Bound)

end Algorithms.MajorityVote.Complexity
