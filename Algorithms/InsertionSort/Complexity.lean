import VeriQuick.Complexity

/-! # Insertion sort complexity specification -/

open VeriQuick.TimeM
open VeriQuick.Complexity

namespace Algorithms.InsertionSort.Complexity

/-- Quadratic in the length of the input list. -/
def Bound (n : Nat) : Nat := n ^ 2

def complexity (impl : List Int → TimeM (List Int)) : Prop :=
  Asymptotic impl (.some Bound)

end Algorithms.InsertionSort.Complexity
