import Algorithms.DFS.Correctness
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import VeriQuick.TimeM

/-! dfs time complexity: O(N + M) -/
open Algorithms.DFS.Correctness
open VeriQuick.TimeM

namespace Algorithms.DFS.Complexity

/-- Count number of edges -/
def edges (g : Graph) : Nat := ∑ v ∈ Finset.range g.size, (g.getD v []).length

def Bound (n m : Nat) : Nat := n + m + 1

/-- Prove time complexity bounds in c * (N + M) -/
def complexity (impl : Nat → Graph → TimeM (Array Bool)) : Prop :=
  ∃ c : Nat, 0 < c ∧ ∀ source g, (impl source g).cost ≤ c * Bound g.size (edges g)

end Algorithms.DFS.Complexity
