import Algorithms.DFS.Complexity
import VeriQuick.Instrumentation

/-! DFS implementation, correctness, and O(N + M) time complexity -/
open Algorithms.DFS.Correctness Algorithms.DFS.Complexity VeriQuick.TimeM

namespace Algorithms.DFS.Impl

/-- Push neighbors to stack -/
def pushAdj : List Nat → List Nat → List Nat
  | [], stack => stack
  | v :: vs, stack => v :: pushAdj vs stack

#instrument pushAdj as pushAdj_timed

@[simp] theorem pushAdj_eq (vs stack : List Nat) : pushAdj vs stack = vs ++ stack := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [pushAdj, ih]

/-- Return unvisited nodes -/
private def unvisited (visited : Array Bool) : Finset Nat :=
  (Finset.range visited.size).filter fun u ↦ visited.getD u false = false

/-- Count outgoing edges of unvisited nodes -/
private def todoEdge (g : Graph) (visited : Array Bool) : Nat :=
  ∑ u ∈ unvisited visited, ((g.getD u []).length + 1)

private theorem unvisited_bound {visited : Array Bool} {u : Nat} (h : visited.getD u true = false) :
    u < visited.size := by
  by_contra! outside
  simp [Array.getD, Nat.not_lt.mpr outside] at h

/-- Visiting a new node removes it and its outgoing edges from the remaining work -/
private theorem todo_dec (g : Graph) (visited : Array Bool) (u : Nat)
    (fresh : visited.getD u true = false) :
    todoEdge g (visited.setIfInBounds u true) + ((g.getD u []).length + 1) =
      todoEdge g visited := by
  have hu := unvisited_bound fresh
  have member : u ∈ unvisited visited := by simpa [unvisited, Array.getD, hu] using fresh
  have remove : unvisited (visited.setIfInBounds u true) = (unvisited visited).erase u := by
    ext v
    by_cases same : u = v
    · subst v
      simp [unvisited, Array.getElem?_setIfInBounds_self_of_lt hu]
    · simp [unvisited, same, Ne.symm same]
  simpa only [todoEdge, remove] using
    Finset.sum_erase_add (unvisited visited) (fun v ↦ (g.getD v []).length + 1) member

/-- dfs -/
def traverse (g : Graph) (visited : Array Bool) (stack : List Nat) : Array Bool :=
  match stack with
  | [] => visited
  | u :: rest =>
      match _skip : visited.getD u true with
      | true => traverse g visited rest
      | false => traverse g (visited.setIfInBounds u true) (pushAdj (g.getD u []) rest)
termination_by todoEdge g visited + stack.length
decreasing_by
  all_goals simp only [pushAdj_eq, List.length_append, List.length_cons]
  · omega
  · have drop := todo_dec g visited u _skip
    omega

attribute [local simp] VeriQuick.Instrumentation.WF.seqEq in
#instrument traverse as traverse_timed

/-- dfs -/
def dfs (source : Nat) (g : Graph) : Array Bool :=
  traverse g (Array.replicate g.size false) [source]

#instrument dfs as dfs_timed

private def Discovered (visited : Array Bool) (stack : List Nat) (v : Nat) : Prop :=
  visited.getD v false = true ∨ (v < visited.size ∧ v ∈ stack)

/-- Discovered nodes have a path from the source -/
private def Invariant (g : Graph) (s : Nat) (visited : Array Bool) (stack : List Nat) : Prop :=
  visited.size = g.size ∧
  (s < g.size → Discovered visited stack s) ∧
  (∀ v, Discovered visited stack v → s < g.size ∧ Reachable g s v) ∧
  (∀ u v, visited.getD u false = true → Edge g u v → Discovered visited stack v)

/-- Skip visited or out-of-bounds node -/
private theorem discover_skip {visited : Array Bool} {u : Nat} (rest : List Nat)
    (skip : visited.getD u true = true) (v : Nat) :
    Discovered visited (u :: rest) v ↔ Discovered visited rest v := by
  have wasVisited (valid : u < visited.size) : visited.getD u false = true := by
    simpa only [Array.getD, dite_eq_left valid] using skip
  simp only [Discovered, List.mem_cons]
  grind

/-- After visiting node `u`, only `visited[u]` changes -/
private theorem visited_update {visited : Array Bool} {u : Nat}
    (hu : u < visited.size) (v : Nat) :
    (visited.setIfInBounds u true).getD v false = true ↔ v = u ∨ visited.getD v false = true := by
  by_cases same : v = u
  · subst v
    simp [Array.getElem?_setIfInBounds_self_of_lt hu]
  · simp [same, Ne.symm same]

/-- Visiting u adds its valid neighbors to the set of discovered nodes -/
private theorem discover_update {g : Graph} {visited : Array Bool} {u : Nat}
    (rest : List Nat) (size : visited.size = g.size) (hu : u < visited.size) (v : Nat) :
    Discovered (visited.setIfInBounds u true) (pushAdj (g.getD u []) rest) v ↔
      Discovered visited (u :: rest) v ∨ Edge g u v := by
  simp only [Discovered, visited_update hu, Array.size_setIfInBounds, pushAdj_eq,
    List.mem_append, List.mem_cons, Edge]
  grind

/-- Preserve invariant after dfs traversal ends -/
private theorem traverse_invariant (g : Graph) (s : Nat) (visited : Array Bool) (stack : List Nat)
    (inv : Invariant g s visited stack) : Invariant g s (traverse g visited stack) [] := by
  fun_induction traverse g visited stack with
  | case1 => exact inv
  | case2 visited u rest skip ih =>
    apply ih
    simpa only [Invariant, discover_skip rest skip] using inv
  | case3 visited u rest fresh ih =>
    apply ih
    obtain ⟨size, source, sound, closed⟩ := inv
    have hu := unvisited_bound fresh
    obtain ⟨sourceValid, path⟩ := sound u (.inr ⟨hu, List.mem_cons_self⟩)
    simp only [Invariant, Array.size_setIfInBounds, discover_update rest size hu,
      visited_update hu]
    refine ⟨size, fun hs ↦ .inl (source hs), ?_, ?_⟩
    · rintro v (alreadyFound | edge)
      · exact sound v alreadyFound
      · exact ⟨sourceValid, path.tail edge⟩
    · rintro a b (rfl | previouslyVisited) edge
      · exact .inr edge
      · exact .inl (closed a b previouslyVisited edge)

/-- Prove dfs correctness -/
theorem dfs_correct : Correct dfs := by
  intro s g
  let initial := Array.replicate g.size false
  have start : Invariant g s initial [s] := by
    refine ⟨by simp [initial], ?_, ?_, ?_⟩
    · intro valid
      exact .inr ⟨by simpa [initial] using valid, List.mem_cons_self⟩
    · intro v found
      obtain ⟨valid, rfl⟩ : v < g.size ∧ v = s := by
        simpa [Discovered, initial, Array.getD] using found
      exact ⟨valid, .refl⟩
    · intro u v wasVisited
      simp [initial, Array.getD] at wasVisited
  have finish : Invariant g s (dfs s g) [] := traverse_invariant g s initial [s] start
  obtain ⟨size, sourceFound, reachable, neighborsFound⟩ := finish
  simp only [Discovered, List.not_mem_nil, and_false, or_false]
    at sourceFound reachable neighborsFound
  refine ⟨size, fun v ↦ ⟨reachable v, ?_⟩⟩
  rintro ⟨valid, path⟩
  induction path with
  | refl => exact sourceFound valid
  | tail _ edge ih => exact neighborsFound _ _ ih edge

/-- `pushAdj()` costs `3k + 2` ticks(`k` neighbors) -/
private theorem pushAdj_cost (vs stack : List Nat) :
    (pushAdj_timed vs stack).2 = 3 * vs.length + 2 := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [pushAdj_timed, ih, Nat.mul_add, Nat.add_assoc]

/-- Cost of dfs for nodes on the stack and their neighbors -/
private abbrev cost (g : Graph) (visited : Array Bool) (stack : List Nat) :=
  (traverse_timed g visited stack).cost

/-- Skip node costs `5` ticks. New visit costs `3k + 11` ticks(`k` neighbors) -/
private theorem step_cost (g : Graph) (visited : Array Bool) (u : Nat) (rest : List Nat) :
    cost g visited (u :: rest) =
      if visited.getD u true then cost g visited rest + 5
      else cost g (visited.setIfInBounds u true) (pushAdj (g.getD u []) rest) +
        3 * (g.getD u []).length + 11 := by
  dsimp only [cost]
  rw [traverse_timed_eq_def]
  dsimp only [PSigma.casesOn, VeriQuick.Instrumentation.WF.seqEq, TimeM.cost]
  simp only [TimeM.done, TimeM.snd_step_prod, TimeM.fst_step_prod,
    TimeM.snd_step, TimeM.fst_step, pushAdj_cost]
  rw [← pushAdj_timed_value (g.getD u []) rest]
  dsimp only [traverse_timed]
  cases visited.getD u true <;> simp +arith

/-- Bounds the cost in terms of the remaining work -/
private theorem traverse_cost (g : Graph) (visited : Array Bool) (stack : List Nat) :
    cost g visited stack ≤ 8 * todoEdge g visited + 5 * stack.length + 2 := by
  induction visited, stack using traverse.induct g with
  | case1 =>
    rw [cost, traverse_timed_eq_def]
    change 2 ≤ _
    omega
  | case2 visited u rest skip ih =>
    simp only [step_cost, skip, ite_true, List.length_cons]
    omega
  | case3 visited u rest fresh ih =>
    have drop := todo_dec g visited u fresh
    simp only [step_cost, fresh, Bool.false_eq_true, ite_false, List.length_cons]
    simp only [pushAdj_eq, List.length_append] at ih ⊢
    omega

/-- Initial work is `M + N` -/
private theorem todo_init (g : Graph) :
    todoEdge g (Array.replicate g.size false) = edges g + g.size := by
  simp [todoEdge, unvisited, edges, Array.getD, Finset.sum_add_distrib]

/-- Prove dfs complexity <= 13 * (N + M + 1) -/
theorem dfs_complexity : complexity dfs_timed := by
  refine ⟨13, by decide, fun s g ↦ ?_⟩
  let initial := Array.replicate g.size false
  have traversal : cost g initial [s] ≤ 8 * (edges g + g.size) + 7 := by
    simpa [initial, todo_init] using traverse_cost g initial [s]
  calc
    (dfs_timed s g).cost = g.size + 6 + cost g initial [s] := by
      simp +arith [dfs_timed, cost, initial, TimeM.cost]
    _ ≤ g.size + 6 + (8 * (edges g + g.size) + 7) := Nat.add_le_add_left traversal _
    _ ≤ 13 * Bound g.size (edges g) := by
      dsimp only [Bound]
      omega

end Algorithms.DFS.Impl
