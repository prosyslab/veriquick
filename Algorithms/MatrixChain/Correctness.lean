namespace Algorithms.MatrixChain.Correctness

inductive Obtainable (dims : Array Nat) : (i j cost : Nat) → Prop where
  | single {i : Nat} : i + 1 < dims.size → Obtainable dims i (i + 1) 0
  | split {i k j cost_ik cost_kj : Nat} :
      Obtainable dims i k cost_ik → Obtainable dims k j cost_kj →
      Obtainable dims i j (cost_ik + cost_kj + dims[i]! * dims[k]! * dims[j]!)

def Optimal (dims : Array Nat) (i j cost : Nat) : Prop :=
  Obtainable dims i j cost ∧ ∀ other, Obtainable dims i j other → cost ≤ other

def Correct (impl : Array Nat → Nat) : Prop :=
  ∀ dims, 2 ≤ dims.size → Optimal dims 0 (dims.size - 1) (impl dims)

end Algorithms.MatrixChain.Correctness
