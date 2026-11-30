import Mathlib.Logic.Relation

/-! dfs correctness -/
namespace Algorithms.DFS.Correctness

abbrev Graph := Array (List Nat)

/-- In grpah g, there exists directed edge u to v -/
def Edge (g : Graph) (u v : Nat) : Prop :=
  u < g.size ∧ v < g.size ∧ v ∈ g.getD u []

abbrev Reachable (g : Graph) := Relation.ReflTransGen (Edge g)

/-- DFS result: `visited[v] = true` iff DFS visits `v` -/
def Correct (impl : Nat → Graph → Array Bool) : Prop :=
  ∀ s g, (impl s g).size = g.size ∧
  ∀ v, (impl s g).getD v false = true ↔ s < g.size ∧ Reachable g s v

end Algorithms.DFS.Correctness
