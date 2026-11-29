namespace Algorithms.ActivitySelection.Correctness

abbrev Activity := Nat × Nat

def WellFormed (a : Activity) : Prop := a.1 < a.2

def Compatible (a b : Activity) : Prop := a.2 ≤ b.1 ∨ b.2 ≤ a.1

def SortedByFinish (xs : List Activity) : Prop :=
  xs.Pairwise (fun a b => a.2 ≤ b.2)

def FeasibleSelection (xs ys : List Activity) : Prop :=
  ys.Sublist xs ∧ ys.Pairwise Compatible

def Correct (impl : List Activity → List Activity) : Prop :=
  ∀ xs, (∀ a ∈ xs, WellFormed a) → SortedByFinish xs →
    FeasibleSelection xs (impl xs) ∧ ∀ ys, FeasibleSelection xs ys → ys.length ≤ (impl xs).length

end Algorithms.ActivitySelection.Correctness
