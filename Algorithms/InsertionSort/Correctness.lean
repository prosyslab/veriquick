import VeriQuick.TimeM

open VeriQuick.TimeM

namespace Algorithms.InsertionSort.Correctness

def Sorted (xs : List Int) : Prop := xs.Pairwise (fun x y => x ≤ y)

def Correct (impl : List Int → List Int) : Prop :=
  ∀ xs, Sorted (impl xs) ∧ (impl xs).Perm xs

end Algorithms.InsertionSort.Correctness
