import VeriQuick.Instrumentation
import Algorithms.ActivitySelection.Correctness
import Algorithms.ActivitySelection.Complexity

open VeriQuick.TimeM
open VeriQuick.Complexity
open Algorithms.ActivitySelection.Correctness
open Algorithms.ActivitySelection.Complexity

namespace Algorithms.ActivitySelection.Impl

/-- `Nat.ble`, wrapped so that `#instrument activitySelectionSince` succeeds.
With an inline guard, `simp` rewrites it to `lastFinish ≤ start` but the negated branch
condition to `start < lastFinish`, so the generated value-preservation proof cannot
match the two branches. Keeping the guard opaque makes them match syntactically. -/
def natBle (a b : Nat) : Bool := Nat.ble a b

#instrument natBle as natBle_timed

theorem natBle_iff {a b : Nat} : natBle a b = true ↔ a ≤ b := by simp [natBle]

/-- Select activities that start at or after `lastFinish`, greedily. -/
def activitySelectionSince (lastFinish : Nat) : List Activity → List Activity
  | [] => []
  | (start, finish) :: rest =>
    if natBle lastFinish start then (start, finish) :: activitySelectionSince finish rest
    else activitySelectionSince lastFinish rest

def activitySelection (xs : List Activity) : List Activity :=
  activitySelectionSince 0 xs

#eval activitySelection [(1, 4), (3, 5), (0, 6), (5, 7), (3, 9), (5, 9), (6, 10),
  (8, 11), (8, 12), (2, 14), (12, 16)] -- [(1, 4), (5, 7), (8, 11), (12, 16)]

theorem activitySelectionSince_start_ge (lastFinish : Nat) (xs : List Activity)
    (wf : ∀ a ∈ xs, WellFormed a) :
    ∀ c ∈ activitySelectionSince lastFinish xs, lastFinish ≤ c.1 := by
  fun_induction activitySelectionSince lastFinish xs with
  | case1 => simp
  | case2 lastFinish start finish rest h ih =>
    have hle : lastFinish ≤ start := natBle_iff.mp h
    obtain ⟨wfHead, wfRest⟩ := List.forall_mem_cons.mp wf
    have hsf : start < finish := wfHead
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hle
    · have hfc : finish ≤ c.1 := ih wfRest c hc
      omega
  | case3 lastFinish start finish rest h ih =>
    have wfRest := (List.forall_mem_cons.mp wf).2
    exact ih wfRest

theorem activitySelectionSince_sublist (lastFinish : Nat) (xs : List Activity) :
    (activitySelectionSince lastFinish xs).Sublist xs := by
  fun_induction activitySelectionSince lastFinish xs with
  | case1 => simp
  | case2 _ _ _ _ _ ih => exact ih.cons_cons _
  | case3 _ _ _ _ _ ih => exact ih.cons _

theorem activitySelectionSince_pairwise (lastFinish : Nat) (xs : List Activity)
    (wf : ∀ a ∈ xs, WellFormed a) :
    (activitySelectionSince lastFinish xs).Pairwise Compatible := by
  fun_induction activitySelectionSince lastFinish xs with
  | case1 => simp
  | case2 lastFinish start finish rest h ih =>
    have wfRest := (List.forall_mem_cons.mp wf).2
    have hlater : ∀ c ∈ activitySelectionSince finish rest, Compatible (start, finish) c := by
      intro c hc
      have hfc : finish ≤ c.1 := activitySelectionSince_start_ge finish rest wfRest c hc
      exact Or.inl hfc
    exact List.Pairwise.cons hlater (ih wfRest)
  | case3 lastFinish start finish rest h ih =>
    have wfRest := (List.forall_mem_cons.mp wf).2
    exact ih wfRest

theorem activitySelectionSince_optimal (lastFinish : Nat) (xs : List Activity)
    (wf : ∀ a ∈ xs, WellFormed a) (sorted : SortedByFinish xs) :
    ∀ ys : List Activity, ys.Sublist xs → ys.Pairwise Compatible → (∀ b ∈ ys, lastFinish ≤ b.1) →
      ys.length ≤ (activitySelectionSince lastFinish xs).length := by
  fun_induction activitySelectionSince lastFinish xs with
  | case1 =>
    intro ys hsub _ _
    simp [List.sublist_nil.mp hsub]
  | case2 lastFinish start finish rest h ih =>
    have wfRest := (List.forall_mem_cons.mp wf).2
    obtain ⟨sortedHead, sortedRest⟩ := List.pairwise_cons.mp sorted
    intro ys hsub hcompat hstart
    cases ys with
    | nil => simp
    | cons b ys' =>
      have hb : b ∈ (start, finish) :: rest := hsub.subset (by simp)
      have hfb : finish ≤ b.2 := by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Nat.le_refl _
        · exact sortedHead b hb
      have hwfb : b.1 < b.2 := wf b hb
      have hstart' : ∀ c ∈ ys', finish ≤ c.1 := by
        intro c hc
        have hbc : b.2 ≤ c.2 := (List.pairwise_cons.mp (sorted.sublist hsub)).1 c hc
        have hcompat_bc : Compatible b c := (List.pairwise_cons.mp hcompat).1 c hc
        rcases hcompat_bc with _ | _ <;> omega
      have hys' : ys'.length ≤ (activitySelectionSince finish rest).length :=
        ih wfRest sortedRest ys' hsub.tail (List.pairwise_cons.mp hcompat).2 hstart'
      simp only [List.length_cons]
      omega
  | case3 lastFinish start finish rest h ih =>
    have hskip : ¬ lastFinish ≤ start := fun hle => h (natBle_iff.mpr hle)
    have wfRest := (List.forall_mem_cons.mp wf).2
    have sortedRest := (List.pairwise_cons.mp sorted).2
    intro ys hsub hcompat hstart
    have hsubRest : ys.Sublist rest := by
      cases hsub with
      | cons _ hsub => exact hsub
      | cons_cons _ hsub => exact absurd (hstart (start, finish) (by simp)) hskip
    exact ih wfRest sortedRest ys hsubRest hcompat hstart

theorem activitySelection_correct : Correct activitySelection := by
  intro xs wf sorted
  refine ⟨⟨activitySelectionSince_sublist 0 xs, activitySelectionSince_pairwise 0 xs wf⟩, ?_⟩
  intro ys ⟨hsub, hcompat⟩
  exact activitySelectionSince_optimal 0 xs wf sorted ys hsub hcompat (fun _ _ => Nat.zero_le _)

#instrument activitySelectionSince as activitySelectionSince_timed
#instrument activitySelection as activitySelection_timed

#eval activitySelectionSince_timed 0 [] -- 0 => 3
#eval activitySelectionSince_timed 0 [(1, 2)] -- 1 => 10 (+7, keep)
#eval activitySelectionSince_timed 0 [(1, 2), (0, 3)] -- 2 => 15 (+5, skip)
#eval activitySelectionSince_timed 0 [(1, 2), (0, 3), (3, 4)] -- 3 => 22 (+7, keep)
#eval activitySelection_timed [(1, 2), (0, 3), (3, 4)] -- 3 => 23

theorem natBle_timed_cost (a b : Nat) : (natBle_timed a b).cost = 2 := rfl

/-- Each activity costs at most 7 ticks. -/
theorem activitySelectionSince_timed_linear (lastFinish : Nat) (xs : List Activity) :
    (activitySelectionSince_timed lastFinish xs).cost ≤ 7 * xs.length + 3 := by
  fun_induction activitySelectionSince lastFinish xs with
  | case1 => simp [activitySelectionSince_timed]
  | case2 lastFinish start _ _ h ih | case3 lastFinish start _ _ h ih =>
    simp only [TimeM.cost] at ih
    have hcost := natBle_timed_cost lastFinish start
    simp only [TimeM.cost] at hcost
    simp [activitySelectionSince_timed, natBle_timed_value, h, hcost]
    omega

theorem activitySelection_timed_linear (xs : List Activity) :
    (activitySelection_timed xs).cost ≤ 7 * xs.length + 4 := by
  have h := activitySelectionSince_timed_linear 0 xs
  simp only [TimeM.cost] at h
  simp [activitySelection_timed]
  omega

theorem activitySelection_complexity : complexity activitySelection_timed := by
  refine ⟨11, 0, by decide, fun xs _ => ?_⟩
  have h := activitySelection_timed_linear xs
  simp only [Size.size, Bound]
  omega

end Algorithms.ActivitySelection.Impl
