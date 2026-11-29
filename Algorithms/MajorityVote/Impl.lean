import VeriQuick.Instrumentation
import Algorithms.MajorityVote.Correctness
import Algorithms.MajorityVote.Complexity

/-!
Boyer–Moore majority vote (MJRTY), in two passes.

The first pass keeps a candidate and its lead: the number of its votes that are
not yet cancelled. A vote for another value cancels one of them. Cancelling two
different votes keeps a majority element a majority element, so a majority
element ends up as the candidate. A list without a majority element also ends
with some candidate, so the second pass checks the candidate's margin.
-/

open VeriQuick.TimeM
open VeriQuick.Instrumentation (natEq intLt)
open Algorithms.MajorityVote.Correctness
open Algorithms.MajorityVote.Complexity

namespace Algorithms.MajorityVote.Impl

/-- First pass. `lead` votes for `cand` are not yet cancelled. With `lead = 0`
there is no candidate, so the next vote becomes the candidate. -/
def candidate (cand lead : Nat) : List Nat → Nat
  | [] => cand
  | x :: xs =>
    if lead = 0 then candidate x 1 xs
    else if x = cand then candidate cand (lead + 1) xs
    else candidate cand (lead - 1) xs

#instrument candidate as candidate_timed

/-- Second pass. The votes for `m` minus all other votes, which is positive
exactly when `m` has a majority. -/
def margin (m : Nat) : List Nat → Int
  | [] => 0
  | x :: xs => if x = m then margin m xs + 1 else margin m xs - 1

#instrument margin as margin_timed

/-- The majority element of `xs`, if there is one. The initial candidate `0` is
never compared, because its lead is `0`. -/
def majority (xs : List Nat) : Option Nat :=
  let cand := candidate 0 0 xs
  if 0 < margin cand xs then some cand else none

#instrument majority as majority_timed

#eval majority [1, 2, 1, 3, 1] -- some 1
#eval majority [1, 2, 3] -- none: the first pass ends with candidate 3
#eval majority [] -- none

#eval majority_timed [] -- (none, 8)
#eval majority_timed [1] -- (some 1, 17)
#eval majority_timed [1, 2] -- (none, 29)

/-! ## Correctness -/

/-- The votes still in play: the `lead` uncancelled votes for `cand`, followed by
the votes not read yet. -/
def inPlay (cand lead : Nat) (xs : List Nat) : List Nat :=
  List.replicate lead cand ++ xs

/-- The invariant of the first pass: a majority element of the votes in play
ends up as the candidate.

`candidate 0 0 xs = m` alone does not survive induction, because the recursive
calls change `cand` and `lead`. The `lead` uncancelled votes act like unread
votes for `cand`, so we put them back in front of the unread votes. Each step
then either keeps the votes in play or removes two different votes from them. -/
theorem candidate_eq_of_isMajority (cand lead : Nat) (xs : List Nat) (m : Nat)
    (major : IsMajority (inPlay cand lead xs) m) :
    candidate cand lead xs = m := by
  fun_induction candidate cand lead xs with
  | case1 cand lead =>
    -- Only votes for `cand` are left, so `m` must be `cand`.
    by_cases mIsCand : cand = m
    · exact mIsCand
    · simp [IsMajority, inPlay, List.count_replicate, mIsCand] at major
  | case2 cand x xs ih =>
    -- No candidate: `x` becomes one. The votes in play are unchanged.
    exact ih (by simpa [inPlay] using major)
  | case3 lead x xs hasLead ih =>
    -- `x` moves from the unread votes to the lead. The votes in play are unchanged.
    exact ih (by simpa [inPlay, List.replicate_succ'] using major)
  | case4 cand lead x xs hasLead differ ih =>
    -- `x` cancels one vote for `cand`: two different votes leave play.
    -- `m` loses at most one of them, while the total loses two.
    apply ih
    simp only [IsMajority, inPlay, List.length_append, List.length_replicate,
      List.length_cons, List.count_append, List.count_replicate, List.count_cons,
      beq_iff_eq] at major ⊢
    by_cases mIsCand : cand = m
    · -- `m` loses the cancelled vote for `cand`. `x` is not a vote for `m`.
      subst mIsCand
      simp [differ] at major ⊢
      omega
    · by_cases mIsX : x = m
      · -- `m` loses the vote `x`.
        subst mIsX
        simp [mIsCand] at major ⊢
        omega
      · -- `m` loses neither vote.
        simp [mIsCand, mIsX] at major ⊢
        omega

/-- The margin is the votes for `m` counted twice, minus all votes. -/
theorem margin_eq (m : Nat) (xs : List Nat) :
    margin m xs = 2 * (xs.count m : Int) - xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases voteForM : x = m <;> simp [margin, voteForM, ih] <;> omega

theorem majority_correct : Correct majority := by
  intro xs m
  simp only [majority, margin_eq]
  constructor
  · intro returned
    split at returned
    · next positive =>
      simp only [Option.some.injEq] at returned
      subst returned
      show xs.length < 2 * xs.count _
      omega
    · simp at returned
  · intro major
    have candIsM := candidate_eq_of_isMajority 0 0 xs m (by simpa [inPlay] using major)
    simp only [IsMajority] at major
    simp [candIsM]
    omega

/-! ## Time complexity -/

/-- Each vote costs at most seven ticks: four when `lead = 0`, seven otherwise.
The empty list costs two. -/
theorem candidate_timed_linear (cand lead : Nat) (xs : List Nat) :
    (candidate_timed cand lead xs).cost ≤ 7 * xs.length + 2 := by
  fun_induction candidate cand lead xs <;> simp_all [candidate_timed, natEq] <;> omega

/-- Each vote costs five ticks, whether or not it is a vote for `m`. The empty
list costs two. -/
theorem margin_timed_cost (m : Nat) (xs : List Nat) :
    (margin_timed m xs).cost = 5 * xs.length + 2 := by
  induction xs with
  | nil => simp [margin_timed]
  | cons x xs ih =>
    simp only [TimeM.cost] at ih
    by_cases voteForM : x = m <;> simp [margin_timed, natEq, voteForM, ih] <;> omega

/-- The two passes, plus four ticks: the call, the comparison, the branch and
the result. -/
theorem majority_timed_cost (xs : List Nat) :
    (majority_timed xs).cost =
      (candidate_timed 0 0 xs).cost + (margin_timed (candidate 0 0 xs) xs).cost + 4 := by
  by_cases positive : intLt 0 (margin_timed (candidate 0 0 xs) xs).1 = true <;>
    simp [majority_timed, candidate_timed_value, positive] <;> omega

theorem majority_timed_bound (xs : List Nat) :
    (majority_timed xs).cost ≤ 12 * xs.length + 8 := by
  have candidateCost := candidate_timed_linear 0 0 xs
  have marginCost := margin_timed_cost (candidate 0 0 xs) xs
  rw [majority_timed_cost]
  omega

/-- For a nonempty list, `12 * n + 8 ≤ 20 * n`. -/
theorem majority_complexity : complexity majority_timed := by
  refine ⟨20, 1, by decide, ?_⟩
  intro xs
  change 1 ≤ xs.length → (majority_timed xs).cost ≤ 20 * xs.length
  intro nonempty
  have costBound := majority_timed_bound xs
  omega

end Algorithms.MajorityVote.Impl
