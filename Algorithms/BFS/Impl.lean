import Algorithms.BFS.Complexity
import VeriQuick.Instrumentation

/-!
BFS implementation, correctness, and O(N + M) time complexity
We model queue with two lists. Currently, VeriQuick cannot instrument `List.reverseAux.`
-/

open Algorithms.BFS.Correctness Algorithms.BFS.Complexity VeriQuick.TimeM

namespace Algorithms.BFS.Impl

/-- Reverse next queue -/
def reverseQueue : List Nat → List Nat → List Nat
  | [], acc => acc
  | u :: rest, acc => reverseQueue rest (u :: acc)

#instrument reverseQueue as reverseQueue_timed

/-- Store queued nodes in two lists -/
structure Queue where
  front : List Nat
  back : List Nat

/-- Add a node to the back of the queue -/
def Queue.enqueue (q : Queue) (v : Nat) : Queue := ⟨q.front, v :: q.back⟩

#instrument Queue.enqueue as enqueue_timed

/-- Remove the first queued node -/
def Queue.dequeue? (q : Queue) : Option (Nat × Queue) :=
  match q.front with
  | u :: rest => some (u, ⟨rest, q.back⟩)
  | [] =>
    match reverseQueue q.back [] with
    | [] => none
    | u :: rest => some (u, ⟨rest, []⟩)

#instrument Queue.dequeue? as dequeue_timed

/-- Check node has distance `-1` (unvisited) -/
def isUnvisited (dist : Distances) (v : Nat) : Bool := dist.getD v 0 == -1

#instrument isUnvisited as isUnvisited_timed

/-- Enqueue unvisited neighbors -/
def enqueueAdj (d : Nat) (dist : Distances) (q : Queue) : List Nat → Distances × Queue
  | [] => (dist, q)
  | v :: vs =>
    if isUnvisited dist v then
      let dist := dist.setIfInBounds v (Int.ofNat d)
      enqueueAdj d dist (q.enqueue v) vs
    else
      enqueueAdj d dist q vs

#instrument enqueueAdj as enqAdj_timed

private theorem reverseQueue_eq (xs acc : List Nat) :
    reverseQueue xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons _ _ ih => simp [reverseQueue, ih, List.append_assoc]

/-- List nodes in dequeue order -/
private def Queue.contents (q : Queue) := q.front ++ q.back.reverse

private theorem dequeue_front {q rest : Queue} {u : Nat}
    (h : q.dequeue? = some (u, rest)) : q.contents = u :: rest.contents := by
  rcases q with ⟨front, back⟩
  unfold Queue.dequeue? at h
  split at h
  · cases h
    simp_all [Queue.contents]
  · split at h
    · contradiction
    · cases h
      simp_all [Queue.contents, reverseQueue_eq]

/-- Return unvisited nodes -/
private def unvisited (dist : Distances) : Finset Nat :=
  (Finset.range dist.size).filter fun v ↦ dist.getD v 0 = -1

private theorem unvisited_bound {dist : Distances} {u : Nat} (fresh : dist.getD u 0 = -1) :
    u < dist.size := by
  by_contra outside
  simp [Array.getD, outside] at fresh

/-- Count remaining work for unvisited and queued nodes -/
private def todo (w : Nat → Nat) (dist : Distances) (q : Queue) :=
  (∑ v ∈ unvisited dist, w v) + (q.contents.map w).sum

private theorem todo_enq (w : Nat → Nat) (dist : Distances) (q : Queue) (v d : Nat)
    (h : isUnvisited dist v = true) :
    todo w (dist.setIfInBounds v (Int.ofNat d)) (q.enqueue v) = todo w dist q := by
  have fresh : dist.getD v 0 = -1 := by simpa [isUnvisited] using h
  have hv := unvisited_bound fresh
  have erase : unvisited (dist.setIfInBounds v (Int.ofNat d)) = (unvisited dist).erase v := by
    ext x
    by_cases eq : v = x
    · subst x; simp [unvisited, hv]
    · simp [unvisited, eq, Ne.symm eq]
  have mem : v ∈ unvisited dist := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, fresh⟩
  have drop := Finset.sum_erase_add (unvisited dist) w mem
  unfold todo
  rw [erase]
  simp [Queue.enqueue, Queue.contents]
  omega

private theorem todo_adj (w : Nat → Nat) (d : Nat) (dist : Distances) (q : Queue)
    (vs : List Nat) :
    let next := enqueueAdj d dist q vs
    todo w next.1 next.2 = todo w dist q := by
  fun_induction enqueueAdj d dist q vs with
  | case1 => rfl
  | case2 dist q v _ fresh _ ih => exact ih.trans (todo_enq w dist q v d fresh)
  | case3 _ _ _ _ _ ih => exact ih

private theorem todo_deq (w : Nat → Nat) (dist : Distances) {q rest : Queue} {u : Nat}
    (h : q.dequeue? = some (u, rest)) : todo w dist rest + w u = todo w dist q := by
  simp [todo, dequeue_front h, Nat.add_left_comm, Nat.add_comm]

/-- bfs -/
def traverse (g : Graph) (dist : Distances) (q : Queue) : Distances :=
  match h : q.dequeue? with
  | none => dist
  | some (u, rest) =>
    let d := (dist.getD u 0).toNat + 1
    let next := enqueueAdj d dist rest (g.getD u [])
    traverse g next.1 next.2
termination_by todo (fun _ ↦ 1) dist q
decreasing_by
  rw [todo_adj]
  have drop := todo_deq (fun _ ↦ 1) dist h
  omega

attribute [local simp] VeriQuick.Instrumentation.WF.seqEq in
#instrument traverse as traverse_timed

/-- bfs -/
def bfs (source : Nat) (g : Graph) : Distances :=
  let dist := (Array.replicate g.size (-1 : Int)).setIfInBounds source 0
  traverse g dist ((⟨[], []⟩ : Queue).enqueue source)

#instrument bfs as bfs_timed

/-- Discovered nodes have a path from the source -/
private structure Invariant (g : Graph) (s depth : Nat) (dist : Distances)
    (curQueue nextQueue nbrs : List Nat) : Prop where
  size_eq : dist.size = g.size
  dist_le : ∀ v, dist.getD v (-1) ≤ (depth : Int) + 1
  distPath : ∀ v, dist.getD v (-1) ≠ -1 →
    ∃ k : Nat, dist.getD v (-1) = (k : Int) ∧ s < g.size ∧ ReachableIn g s v k
  sourceFound : s < g.size → dist.getD s (-1) = 0
  curDepth : ∀ u ∈ curQueue, dist.getD u (-1) = (depth : Int)
  nextDepth : ∀ u ∈ nextQueue, dist.getD u (-1) = (depth : Int) + 1
  nbrPath : ∀ v ∈ nbrs, v < g.size → s < g.size ∧ ReachableIn g s v (depth + 1)
  neighborsFound : ∀ u v, Edge g u v → 0 ≤ dist.getD u (-1) →
    u ∉ curQueue → u ∉ nextQueue → (dist.getD u (-1) = (depth : Int) → v ∉ nbrs) →
    0 ≤ dist.getD v (-1) ∧ dist.getD v (-1) ≤ dist.getD u (-1) + 1

/-- Preserve invariant when moving to next depth -/
private theorem nxt_depth_invariant {g s depth dist nextQueue}
    (inv : Invariant g s depth dist [] nextQueue []) :
    Invariant g s (depth + 1) dist (reverseQueue nextQueue []) [] [] := { inv with
  dist_le v := (inv.dist_le v).trans (by omega)
  curDepth := by simpa [reverseQueue_eq] using inv.nextDepth
  nextDepth := by simp
  nbrPath := by simp
  neighborsFound u v edge marked outside _ _ :=
    inv.neighborsFound u v edge marked (by simp) (by simpa [reverseQueue_eq] using outside)
      (by simp) }

/-- Read a stored distance with either default value -/
private theorem read_dist {dist : Distances} {u depth : Nat}
    (stored : dist.getD u (-1) = (depth : Int)) :
    u < dist.size ∧ dist.getD u 0 = (depth : Int) := by
  by_cases hu : u < dist.size
  · exact ⟨hu, by simpa [Array.getD, hu] using stored⟩
  · simp [Array.getD, hu] at stored

/-- Preserve invariant when dequeuing a node -/
private theorem dequeue_invariant {g s depth dist u curQueue nextQueue}
    (inv : Invariant g s depth dist (u :: curQueue) nextQueue []) :
    Invariant g s depth dist curQueue nextQueue (g.getD u []) := by
  have stored := inv.curDepth u List.mem_cons_self
  obtain ⟨k, distance, valid, path⟩ := inv.distPath u (by omega)
  obtain rfl : k = depth := by omega
  have hu : u < g.size := inv.size_eq ▸ (read_dist stored).1
  exact { inv with
    curDepth v mem := inv.curDepth v (.tail _ mem)
    nbrPath v mem hv := ⟨valid, path.tail ⟨hu, hv, mem⟩⟩
    neighborsFound a v edge marked outside later scanned := by
      apply inv.neighborsFound a v edge marked _ later (by simp)
      rw [List.mem_cons]
      rintro (rfl | pending)
      · exact scanned stored edge.2.2
      · exact outside pending }

/-- Skip visited or out-of-bounds node -/
private theorem discover_skip {g s depth dist curQueue nextQueue v rest}
    (inv : Invariant g s depth dist curQueue nextQueue (v :: rest)) (skip : dist.getD v 0 ≠ -1) :
    Invariant g s depth dist curQueue nextQueue rest := { inv with
  nbrPath w mem := inv.nbrPath w (.tail _ mem)
  neighborsFound u w edge marked outside later scanned := by
    by_cases done : w = v ∧ dist.getD u (-1) = (depth : Int)
    · obtain ⟨rfl, level⟩ := done
      have hw : w < dist.size := inv.size_eq.symm ▸ edge.2.1
      have visited : dist.getD w (-1) ≠ -1 := by simpa [Array.getD, hw] using skip
      obtain ⟨k, stored, _, _⟩ := inv.distPath w visited
      exact ⟨by omega, level ▸ inv.dist_le w⟩
    · apply inv.neighborsFound u w edge marked outside later
      intro level
      simp [show w ≠ v from fun eq ↦ done ⟨eq, level⟩, scanned level] }

/-- After visiting node `u`, only `dist[u]` changes -/
private theorem dist_update {dist : Distances} {u : Nat} (hu : u < dist.size)
    (depth v : Nat) : (dist.setIfInBounds u (Int.ofNat depth)).getD v (-1) =
      if u = v then (depth : Int) else dist.getD v (-1) := by
  rcases eq_or_ne u v with rfl | ne
  · simp [hu]
  · simp [ne]

/-- Preserve invariant after visiting new node -/
private theorem new_visit_invariant {g s depth dist curQueue nextQueue v rest}
    (inv : Invariant g s depth dist curQueue nextQueue (v :: rest)) (fresh : dist.getD v 0 = -1) :
    Invariant g s depth (dist.setIfInBounds v (Int.ofNat (depth + 1))) curQueue
      (v :: nextQueue) rest := by
  have hv := unvisited_bound fresh
  have missing : dist.getD v (-1) = -1 := by simpa only [Array.getD, dite_eq_left hv] using fresh
  obtain ⟨valid, path⟩ := inv.nbrPath v List.mem_cons_self (inv.size_eq ▸ hv)
  have keep {u : Nat} (visited : dist.getD u (-1) ≠ -1) :
      (dist.setIfInBounds v (Int.ofNat (depth + 1))).getD u (-1) = dist.getD u (-1) := by
    have ne : v ≠ u := fun eq ↦ visited (eq ▸ missing)
    rw [dist_update hv, ite_eq_right ne]
  have preserve {u : Nat} {k : Int} (stored : dist.getD u (-1) = k) (hk : k ≠ -1) :=
    (keep (stored ▸ hk)).trans stored
  have here : (dist.setIfInBounds v (Int.ofNat (depth + 1))).getD v (-1) = (depth : Int) + 1 := by
    simp [hv]
  exact {
    size_eq := by simpa using inv.size_eq
    dist_le u := by
      rw [dist_update hv]
      split
      · omega
      · exact inv.dist_le u
    distPath u marked := by
      by_cases same : v = u
      · subst u
        exact ⟨depth + 1, here, valid, path⟩
      · rw [dist_update hv, ite_eq_right same] at marked ⊢
        exact inv.distPath u marked
    sourceFound hs := preserve (inv.sourceFound hs) (by decide)
    curDepth u mem := preserve (inv.curDepth u mem) (by omega)
    nextDepth u mem := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact here
      · exact preserve (inv.nextDepth u mem) (by omega)
    nbrPath w mem := inv.nbrPath w (.tail _ mem)
    neighborsFound u w edge marked outside later scanned := by
      have parent : v ≠ u := fun eq ↦ later (by simp [eq])
      simp only [dist_update hv _ u, ite_eq_right parent] at marked scanned ⊢
      by_cases current : w = v ∧ dist.getD u (-1) = (depth : Int)
      · obtain ⟨rfl, level⟩ := current
        exact ⟨by omega, by omega⟩
      · have done := inv.neighborsFound u w edge marked outside (fun mem ↦ later (.tail _ mem))
            (fun level ↦ by simp [show w ≠ v from fun eq ↦ current ⟨eq, level⟩, scanned level])
        rwa [keep (by omega : dist.getD w (-1) ≠ -1)] }

/-- Refill front list when empty -/
private def Queue.refill (q : Queue) : Queue :=
  match q.front with
  | [] => ⟨reverseQueue q.back [], []⟩
  | _ :: _ => q

private theorem dequeue_refill (q : Queue) :
    q.dequeue? = match q.refill.front with
      | [] => none
      | u :: rest => some (u, ⟨rest, q.refill.back⟩) := by
  rcases q with ⟨_ | front, back⟩ <;> rfl

/-- Preserve invariant while scanning neighbors -/
private theorem enqAdj_invariant {g s depth dist q vs}
    (inv : Invariant g s depth dist q.front q.back vs) :
    let next := enqueueAdj (depth + 1) dist q vs
    Invariant g s depth next.1 next.2.front next.2.back [] := by
  fun_induction enqueueAdj (depth + 1) dist q vs with
  | case1 => exact inv
  | case2 _ _ _ _ fresh _ ih =>
    exact ih (new_visit_invariant inv (by simpa [isUnvisited] using fresh))
  | case3 _ _ _ _ skip ih => exact ih (discover_skip inv (by simpa [isUnvisited] using skip))

/-- Preserve invariant after bfs traversal ends -/
private theorem traverse_invariant (g : Graph) (s : Nat) (dist : Distances) (q : Queue)
    (depth : Nat) (inv : Invariant g s depth dist q.refill.front q.refill.back []) :
    ∃ lastDepth, Invariant g s lastDepth (traverse g dist q) [] [] [] := by
  fun_induction traverse g dist q generalizing depth with
  | case1 dist q empty =>
    refine ⟨depth, ?_⟩
    rcases q with ⟨_ | front, back⟩
    · cases h : reverseQueue back [] <;> simp_all [Queue.dequeue?, Queue.refill]
    · simp [Queue.dequeue?] at empty
  | case2 dist q u rest found d next ih =>
    rw [dequeue_refill] at found
    split at found
    · contradiction
    · rename_i v tail front
      cases found
      rw [front] at inv
      have stored := inv.curDepth u List.mem_cons_self
      have hd : d = depth + 1 := by simp [d, (read_dist stored).2]
      have scanned : Invariant g s depth next.1 next.2.front next.2.back [] := by
        dsimp only [next]
        rw [hd]
        exact enqAdj_invariant (dequeue_invariant inv)
      cases front : next.2.front with
      | nil =>
        rw [front] at scanned
        exact ih (depth + 1) (by simpa [Queue.refill, front] using nxt_depth_invariant scanned)
      | cons => exact ih depth (by simpa [Queue.refill, front] using scanned)

/-- `dist[v]`: a lower bound on path lengths to `v` -/
private theorem dist_bound {g s depth dist} (finish : Invariant g s depth dist [] [] [])
    {v k} (valid : s < g.size) (path : ReachableIn g s v k) :
    0 ≤ dist.getD v (-1) ∧ dist.getD v (-1) ≤ (k : Int) := by
  induction path with
  | refl => simp [finish.sourceFound valid]
  | tail _ edge ih =>
    have found := finish.neighborsFound _ _ edge ih.1 (by simp) (by simp) (by simp)
    exact ⟨found.1, by omega⟩

/-- `v` is unreachable iff `dist[v] = -1` -/
private theorem unreachable {g s depth dist}
    (finish : Invariant g s depth dist [] [] []) (v : Nat) :
    dist.getD v (-1) = -1 ↔ ¬ (s < g.size ∧ ∃ k, ReachableIn g s v k) := by
  constructor
  · rintro missing ⟨valid, k, path⟩
    have reached := (dist_bound finish valid path).1
    omega
  · intro noPath
    by_contra visited
    obtain ⟨k, _, valid, path⟩ := finish.distPath v visited
    exact noPath ⟨valid, k, path⟩

/-- If `dist[v] >= 0`, `dist[v]` is shortest distance from `s` -/
private theorem shortest {g s depth dist}
    (finish : Invariant g s depth dist [] [] []) (v k : Nat) :
    dist.getD v (-1) = (k : Int) ↔ s < g.size ∧ ShortestDistance g s v k := by
  constructor
  · intro stored
    obtain ⟨t, distance, valid, path⟩ := finish.distPath v (by omega)
    obtain rfl : t = k := by omega
    refine ⟨valid, path, fun w other ↦ ?_⟩
    have upper := (dist_bound finish valid other).2
    omega
  · rintro ⟨valid, path, minimal⟩
    obtain ⟨nonneg, upper⟩ := dist_bound finish valid path
    obtain ⟨t, stored, _, other⟩ := finish.distPath v (by omega)
    have lower := minimal t other
    omega

/-- `dist[source] = 0` -/
private theorem initial_invariant {g : Graph} {s : Nat} (valid : s < g.size) :
    let dist := (Array.replicate g.size (-1 : Int)).setIfInBounds s 0
    Invariant g s 0 dist [s] [] [] := by
  let initial := Array.replicate g.size (-1 : Int)
  let dist := initial.setIfInBounds s 0
  have read (v : Nat) : dist.getD v (-1) = if s = v then 0 else -1 := by
    have hs : s < initial.size := by simpa [initial] using valid
    simpa [dist, initial, Array.getD] using dist_update hs 0 v
  change Invariant g s 0 dist [s] [] []
  exact {
    size_eq := by simp [dist, initial]
    dist_le v := by
      rw [read]
      split <;> decide
    distPath v marked := by
      by_cases same : s = v
      · subst v
        exact ⟨0, by simp [read], valid, .refl⟩
      · simp [read, same] at marked
    sourceFound _ := by simp [read]
    curDepth := by simp [read]
    nextDepth := by simp
    nbrPath := by simp
    neighborsFound u v _ marked outside _ _ := by
      have different : s ≠ u := fun eq ↦ outside (by simp [eq])
      simp [read, different] at marked }

/-- Prove bfs correctness -/
theorem bfs_correct : Correct bfs := by
  intro s g
  let initial := Array.replicate g.size (-1 : Int)
  by_cases valid : s < g.size
  · let q := (⟨[], []⟩ : Queue).enqueue s
    obtain ⟨_, finish⟩ := traverse_invariant g s (initial.setIfInBounds s 0) q 0
      (initial_invariant valid)
    exact ⟨finish.size_eq, fun v ↦ ⟨unreachable finish v, shortest finish v⟩⟩
  · have noNeighbors : g.getD s [] = [] := by simp [Array.getD, valid]
    have unchanged : initial.setIfInBounds s 0 = initial :=
      Array.setIfInBounds_eq_of_size_le (by simpa [initial] using Nat.le_of_not_lt valid)
    have result : bfs s g = initial := by
      unfold bfs
      change traverse g (initial.setIfInBounds s 0) _ = _
      rw [unchanged, traverse.eq_def]
      simp only [Queue.enqueue, Queue.dequeue?, reverseQueue, noNeighbors, enqueueAdj]
      rw [traverse.eq_def]
      rfl
    simp [result, initial, valid, Array.getD]

/-- `reverseQueue()` costs `3n + 2` ticks -/
private theorem reverseQueue_cost (xs acc : List Nat) :
    (reverseQueue_timed xs acc).cost = 3 * xs.length + 2 := by
  induction xs generalizing acc with
  | nil => rfl
  | cons u xs ih =>
    have ticks := ih (u :: acc)
    simp only [TimeM.cost] at ticks
    simp +arith [reverseQueue_timed, TimeM.cost, ticks]

private theorem reverse_result (xs acc : List Nat) :
    reverseQueue_timed xs acc = (reverseQueue xs acc, 3 * xs.length + 2) :=
  Prod.ext (reverseQueue_timed_value xs acc) (reverseQueue_cost xs acc)

private theorem enqueue_result (q : Queue) (v : Nat) :
    enqueue_timed q v = (q.enqueue v, 5) := rfl

private theorem isUnvisited_result (dist : Distances) (v : Nat) :
    isUnvisited_timed dist v = (isUnvisited dist v, 4) :=
  Prod.ext (isUnvisited_timed_value dist v) rfl

/-- Count dequeue and reversal costs -/
private theorem dequeue_cost (q : Queue) :
    match q.dequeue? with
    | none => (dequeue_timed q).cost = 9
    | some (_, rest) => (dequeue_timed q).cost + 3 * rest.back.length =
        3 * q.back.length + (if q.front.isEmpty then 12 else 7) := by
  rcases q with ⟨front, back⟩
  cases front with
  | cons u front => simp +arith [Queue.dequeue?, dequeue_timed, TimeM.cost, TimeM.seq]
  | nil =>
    cases h : reverseQueue back [] with
    | nil =>
      have hb : back = [] := by simpa [reverseQueue_eq] using h
      subst back
      rfl
    | cons u rest =>
      simp +arith [Queue.dequeue?, dequeue_timed, TimeM.cost, TimeM.seq, reverse_result, h]

/-- Skip node costs `7` ticks. New visit costs `14` ticks -/
private theorem step_cost (d : Nat) (dist : Distances) (q : Queue) (v : Nat) (vs : List Nat) :
    (enqAdj_timed d dist q (v :: vs)).cost =
      if isUnvisited dist v then
        (enqAdj_timed d (dist.setIfInBounds v (Int.ofNat d)) (q.enqueue v) vs).cost + 14
      else (enqAdj_timed d dist q vs).cost + 7 := by
  rw [enqAdj_timed.eq_2]
  cases h : isUnvisited dist v <;>
    simp +arith [TimeM.cost, TimeM.seq, isUnvisited_result, enqueue_result, h] <;> rfl

/-- Cost of scanning neighbor nodes -/
private theorem adj_cost (d : Nat) (dist : Distances) (q : Queue) (vs : List Nat) :
    (enqAdj_timed d dist q vs).cost + 3 * (enqueueAdj d dist q vs).2.back.length ≤
      17 * vs.length + 3 + 3 * q.back.length := by
  induction vs generalizing dist q with
  | nil => simp [enqAdj_timed, enqueueAdj, TimeM.cost]
  | cons v vs ih =>
    cases h : isUnvisited dist v with
    | false =>
      have tail := ih dist q
      simp only [step_cost, enqueueAdj, h, Bool.false_eq_true, ite_false, List.length_cons]
      omega
    | true =>
      have tail := ih (dist.setIfInBounds v (Int.ofNat d)) (q.enqueue v)
      simp only [step_cost, enqueueAdj, h, ite_true, List.length_cons]
      change _ + 3 * _ ≤ 17 * vs.length + 3 + 3 * (q.back.length + 1) at tail
      omega

/-- Cost of bfs for nodes in queue and its neighbors -/
private abbrev cost (g : Graph) (dist : Distances) (q : Queue) :=
  (traverse_timed g dist q).cost

/-- Count the cost of one traversal step -/
private theorem traverse_step (g : Graph) (dist : Distances) (q : Queue) :
    cost g dist q = (dequeue_timed q).cost +
      match q.dequeue? with
      | none => 2
      | some (u, rest) =>
        let d := (dist.getD u 0).toNat + 1
        let vs := g.getD u []
        let next := enqueueAdj d dist rest vs
        (enqAdj_timed d dist rest vs).cost + cost g next.1 next.2 + 9 := by
  dsimp only [cost]
  rw [traverse_timed_eq_def]
  dsimp only [PSigma.casesOn, VeriQuick.Instrumentation.WF.seqEq, TimeM.cost]
  simp only [TimeM.snd_step_prod, TimeM.fst_step_prod, TimeM.snd_step, TimeM.fst_step,
    TimeM.done, enqAdj_timed_value]
  have deq := dequeue_timed_value q
  split
  · rename_i empty
    rw [deq.symm.trans empty]
    simp +arith
  · rename_i u rest found
    rw [deq.symm.trans found]
    dsimp only [traverse_timed]
    have scan := enqAdj_timed_value ((dist.getD u 0).toNat + 1) dist rest (g.getD u [])
    simp +arith only [zero_add, Nat.reduceAdd, Int.ofNat_eq_natCast, Int.cast_ofNat_Int,
      Array.getD_eq_getD_getElem?, Nat.add_eq, add_zero]
    exact congrArg (fun p : Distances × Queue ↦ cost g p.1 p.2) scan

/-- 24 ticks per queued node 17 per outgoing edge -/
private def weight (g : Graph) (u : Nat) := 24 + 17 * (g.getD u []).length

/-- Bounds the cost in terms of the remaining work -/
private theorem traverse_cost (g : Graph) (dist : Distances) (q : Queue) :
    cost g dist q ≤ todo (weight g) dist q + 3 * q.back.length + 11 := by
  induction dist, q using traverse.induct g with
  | case1 dist q empty =>
    have pop := dequeue_cost q
    simp only [empty] at pop
    rw [traverse_step, empty]
    dsimp only
    omega
  | case2 dist q u rest found d next ih =>
    have scan := adj_cost d dist rest (g.getD u [])
    have budget := todo_adj (weight g) d dist rest (g.getD u [])
    have spent := todo_deq (weight g) dist found
    have pop := dequeue_cost q
    simp only [found] at pop
    rw [traverse_step, found]
    dsimp only [next, d, weight] at ih scan budget spent ⊢
    split at pop <;> omega

/-- Initialization costs `N + 13` ticks -/
private theorem bfs_start_cost (s : Nat) (g : Graph) :
    let dist := (Array.replicate g.size (-1 : Int)).setIfInBounds s 0
    (bfs_timed s g).cost = g.size + 13 + cost g dist ((⟨[], []⟩ : Queue).enqueue s) := by
  simp +arith [bfs_timed, cost, TimeM.cost, TimeM.seq, enqueue_result,
    VeriQuick.Instrumentation.int_neg_value]

/-- Initial work is `24N + 17M` -/
private theorem todo_init (g : Graph) :
    todo (weight g) (Array.replicate g.size (-1)) ⟨[], []⟩ =
      24 * g.size + 17 * edges g := by
  have allNodes : unvisited (Array.replicate g.size (-1)) = Finset.range g.size := by
    ext v
    by_cases hv : v < g.size <;> simp [unvisited, hv]
  have edgesSum := Finset.sum_nsmul (Finset.range g.size) 17 (fun v ↦ (g.getD v []).length)
  simpa [todo, allNodes, Queue.contents, weight, Finset.sum_add_distrib, edges,
    Nat.nsmul_eq_mul, Nat.mul_comm] using edgesSum

/-- Prove bfs complexity <= 51 * (N + M + 1) -/
theorem bfs_complexity : complexity bfs_timed := by
  refine ⟨51, by decide, fun s g ↦ ?_⟩
  suffices (bfs_timed s g).cost ≤ 25 * g.size + 17 * edges g + 51 by
    unfold Bound
    omega
  let initial := Array.replicate g.size (-1 : Int)
  let dist := initial.setIfInBounds s 0
  let empty : Queue := ⟨[], []⟩
  have start : todo (weight g) initial empty = _ := todo_init g
  have run := traverse_cost g dist (empty.enqueue s)
  rw [bfs_start_cost]
  change cost g dist (empty.enqueue s) ≤ todo (weight g) dist (empty.enqueue s) + 3 + 11 at run
  change g.size + 13 + cost g dist (empty.enqueue s) ≤ _
  by_cases valid : s < g.size
  · have fresh : isUnvisited initial s = true := by simp [isUnvisited, initial, valid]
    have keep : todo (weight g) dist (empty.enqueue s) = _ :=
      todo_enq (weight g) initial empty s 0 fresh
    omega
  · have unchanged : dist = initial :=
      Array.setIfInBounds_eq_of_size_le (by simpa [initial] using Nat.le_of_not_lt valid)
    have extra : todo (weight g) dist (empty.enqueue s)
        = todo (weight g) initial empty + 24 := by
      simp [unchanged, todo, empty, Queue.enqueue, Queue.contents, weight, Array.getD, valid]
    omega

end Algorithms.BFS.Impl
