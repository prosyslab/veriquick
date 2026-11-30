import Mathlib.Logic.Relation

/-! bfs correctness -/
namespace Algorithms.BFS.Correctness

abbrev Graph := Array (List Nat)
abbrev Distances := Array Int

/-- In grpah g, there exists directed edge u to v -/
def Edge (g : Graph) (u v : Nat) : Prop :=
  u < g.size ∧ v < g.size ∧ v ∈ g.getD u []

/-- `v` is reachable from `s` in exactly `d` steps -/
inductive ReachableIn (g : Graph) (s : Nat) : (v d : Nat) → Prop where
  | refl : ReachableIn g s s 0
  | tail {u v d} : ReachableIn g s u d → Edge g u v → ReachableIn g s v (d + 1)

/-- A shortest path from `s` to `v` has `d` edges -/
def ShortestDistance (g : Graph) (s v d : Nat) : Prop :=
  ReachableIn g s v d ∧ ∀ k, ReachableIn g s v k → d ≤ k

/-- `dist[v]` is shortest distance from `s` to `v`. If `-1`, unreachable node. -/
def Correct (impl : Nat → Graph → Distances) : Prop :=
  ∀ s g, (impl s g).size = g.size ∧
  ∀ v, ((impl s g).getD v (-1) = -1 ↔ ¬ (s < g.size ∧ ∃ k, ReachableIn g s v k)) ∧
    ∀ d : Nat, (impl s g).getD v (-1) = (d : Int) ↔
      s < g.size ∧ ShortestDistance g s v d

end Algorithms.BFS.Correctness
