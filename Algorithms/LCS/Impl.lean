import VeriQuick.Instrumentation
import Algorithms.LCS.Correctness
import Algorithms.LCS.Complexity

/-!
Row-by-row dynamic programming over suffixes. For each suffix `xs` of the
first input, `table xs ys` is a row with one entry per suffix of `ys`
(`ys.drop 0`, ..., `ys.drop ys.length = []`). Each entry stores a longest
common subsequence together with its length, so comparing two entries is O(1)
and each row update is O(ys.length).

Using the standard recurrence, `step x ys row` turns the row for `xs` into the
row for `x :: xs`:
* if `x = y`, the entry for `y :: ys` is `x ::` (the entry for `xs` and `ys`);
* otherwise, it is the longer of the entries for (`x :: xs`, `ys`) and (`xs`, `y :: ys`).
-/

open VeriQuick.TimeM
open Algorithms.LCS.Correctness
open Algorithms.LCS.Complexity

namespace Algorithms.LCS.Impl

/-- A table entry: a common subsequence and its cached length. -/
abbrev Entry := Nat × List Nat

/-- The first entry of a row; rows built below are never empty. -/
def headEntry : List Entry → Entry
  | e :: _ => e
  | [] => (0, [])

#instrument headEntry as headEntry_timed

/-- `Nat.ble`, wrapped as in `ActivitySelection`: with an inline guard, `simp`
normalizes the two branch conditions differently and the generated
value-preservation proof for `longer` fails. -/
def natBle (a b : Nat) : Bool := Nat.ble a b

#instrument natBle as natBle_timed

/-- The longer of two entries (the first on ties), comparing cached lengths in O(1). -/
def longer (a b : Entry) : Entry :=
  if natBle b.1 a.1 then a else b

#instrument longer as longer_timed

/-- The row for `xs = []`: one empty entry per suffix of `ys`, including `[]`. -/
def initRow : List Nat → List Entry
  | [] => [(0, [])]
  | _ :: ys => (0, []) :: initRow ys

#instrument initRow as initRow_timed

/-- Given the row for `xs`, build the row for `x :: xs`.
Entry `j` of either row is for the suffix `ys.drop j`. -/
def step (x : Nat) : List Nat → List Entry → List Entry
  | y :: ys, p :: ps =>
    let rest := step x ys ps
    let entry :=
      if Nat.beq x y then
        let diag := headEntry ps
        (diag.1 + 1, x :: diag.2)
      else longer (headEntry rest) p
    entry :: rest
  | _, _ => [(0, [])]

#instrument step as step_timed

/-- The row for `xs`, one `step` per element of `xs`. -/
def table : List Nat → List Nat → List Entry
  | [], ys => initRow ys
  | x :: xs, ys => step x ys (table xs ys)

#instrument table as table_timed

/-- A longest common subsequence of `xs` and `ys`. -/
def lcs (xs ys : List Nat) : List Nat :=
  (headEntry (table xs ys)).2

#instrument lcs as lcs_timed

#eval lcs [1, 2, 3, 2, 4, 1, 2] [2, 4, 3, 1, 2, 1] -- [2, 3, 2, 1]
#eval lcs [1, 2, 3] [3, 2, 1] -- [1]
#eval lcs [] [1, 2] -- []

/-! ## Correctness -/

/-- With an empty side, the only common subsequence is `[]`. -/
private theorem isLCS_nil_left (ys : List Nat) : IsLCS [] ys [] := by
  refine ⟨⟨List.Sublist.slnil, List.nil_sublist ys⟩, ?_⟩
  intro ws common
  simp [List.sublist_nil.mp common.1]

private theorem isLCS_nil_right (xs : List Nat) : IsLCS xs [] [] := by
  refine ⟨⟨List.nil_sublist xs, List.Sublist.slnil⟩, ?_⟩
  intro ws common
  simp [List.sublist_nil.mp common.2]

/-- Equal heads: keep the shared head and recurse on both tails. -/
private theorem isLCS_cons_eq (x : Nat) (xs ys zs : List Nat) (opt : IsLCS xs ys zs) :
    IsLCS (x :: xs) (x :: ys) (x :: zs) := by
  obtain ⟨⟨inXs, inYs⟩, longest⟩ := opt
  refine ⟨⟨inXs.cons_cons x, inYs.cons_cons x⟩, ?_⟩
  intro ws ⟨wsXs, wsYs⟩
  cases ws with
  | nil => simp
  | cons w ws => simpa using longest ws ⟨wsXs.tail, wsYs.tail⟩

/-- Different heads: a common subsequence cannot start with both heads, so it
survives dropping one of them. -/
private theorem common_cons_ne {x y : Nat} {xs ys ws : List Nat} (heads : x ≠ y)
    (common : CommonSubseq (x :: xs) (y :: ys) ws) :
    CommonSubseq (x :: xs) ys ws ∨ CommonSubseq xs (y :: ys) ws := by
  obtain ⟨wsXs, wsYs⟩ := common
  cases ws with
  | nil => exact Or.inl ⟨wsXs, List.nil_sublist ys⟩
  | cons w ws =>
    rcases List.sublist_cons_iff.mp wsXs with inXs | ⟨_, xHead, _⟩
    · exact Or.inr ⟨inXs, wsYs⟩
    · rcases List.sublist_cons_iff.mp wsYs with inYs | ⟨_, yHead, _⟩
      · exact Or.inl ⟨wsXs, inYs⟩
      · simp only [List.cons.injEq] at xHead yHead
        exact absurd (xHead.1.symm.trans yHead.1) heads

/-- The entry caches its list's length, and the list is an LCS of `xs` and `ys`. -/
def Good (xs ys : List Nat) (e : Entry) : Prop :=
  e.1 = e.2.length ∧ IsLCS xs ys e.2

/-- The key invariant: the row for `xs` has one `Good` entry for each suffix of `ys`,
from `ys` itself down to `[]`. -/
inductive RowGood (xs : List Nat) : List Nat → List Entry → Prop
  | nil {e : Entry} : Good xs [] e → RowGood xs [] [e]
  | cons {y : Nat} {ys : List Nat} {e : Entry} {es : List Entry} :
      Good xs (y :: ys) e → RowGood xs ys es → RowGood xs (y :: ys) (e :: es)

theorem headEntry_good {xs ys : List Nat} {row : List Entry} (h : RowGood xs ys row) :
    Good xs ys (headEntry row) := by
  cases h with
  | nil good => exact good
  | cons good _ => exact good

theorem initRow_good (ys : List Nat) : RowGood [] ys (initRow ys) := by
  induction ys with
  | nil => exact RowGood.nil ⟨rfl, isLCS_nil_left []⟩
  | cons y ys ih => exact RowGood.cons ⟨rfl, isLCS_nil_left (y :: ys)⟩ ih

/-- Equal heads extend the diagonal entry. -/
theorem good_match {x : Nat} {xs ys : List Nat} {diag : Entry} (h : Good xs ys diag) :
    Good (x :: xs) (x :: ys) (diag.1 + 1, x :: diag.2) := by
  obtain ⟨len, opt⟩ := h
  exact ⟨by simp [len], isLCS_cons_eq x xs ys diag.2 opt⟩

/-- Different heads take the longer of the entries that drop `y` and drop `x`. -/
theorem good_longer {x y : Nat} {xs ys : List Nat} {a b : Entry} (heads : x ≠ y)
    (ha : Good (x :: xs) ys a) (hb : Good xs (y :: ys) b) :
    Good (x :: xs) (y :: ys) (longer a b) := by
  obtain ⟨aLen, ⟨aXs, aYs⟩, aLongest⟩ := ha
  obtain ⟨bLen, ⟨bXs, bYs⟩, bLongest⟩ := hb
  have bound : ∀ ws, CommonSubseq (x :: xs) (y :: ys) ws →
      ws.length ≤ a.1 ∨ ws.length ≤ b.1 := by
    intro ws common
    rcases common_cons_ne heads common with c | c
    · exact Or.inl (aLen ▸ aLongest ws c)
    · exact Or.inr (bLen ▸ bLongest ws c)
  unfold longer
  split
  · next keep =>
    have : b.1 ≤ a.1 := by simpa [natBle] using keep
    refine ⟨aLen, ⟨aXs, aYs.cons y⟩, fun ws c => ?_⟩
    have := bound ws c
    omega
  · next swap =>
    have : ¬ b.1 ≤ a.1 := by simpa [natBle] using swap
    refine ⟨bLen, ⟨bXs.cons x, bYs⟩, fun ws c => ?_⟩
    have := bound ws c
    omega

/-- One `step` turns a good row for `xs` into a good row for `x :: xs`. -/
theorem step_good (x : Nat) {xs ys : List Nat} {prev : List Entry} (h : RowGood xs ys prev) :
    RowGood (x :: xs) ys (step x ys prev) := by
  induction h with
  | nil _ => exact RowGood.nil ⟨rfl, isLCS_nil_right (x :: xs)⟩
  | @cons y ys p ps hp hps ih =>
    simp only [step]
    refine RowGood.cons ?_ ih
    split
    · next heads =>
      have := Nat.eq_of_beq_eq_true heads
      subst this
      exact good_match (headEntry_good hps)
    · next heads =>
      exact good_longer (by simpa using heads) (headEntry_good ih) hp

theorem table_good (xs ys : List Nat) : RowGood xs ys (table xs ys) := by
  induction xs with
  | nil => exact initRow_good ys
  | cons x xs ih => exact step_good x ih

theorem lcs_correct : Correct lcs :=
  fun xs ys => (headEntry_good (table_good xs ys)).2

/-! ## Complexity -/

#eval (lcs_timed [1, 2, 3] [4, 5, 6]).cost -- 168
#eval (lcs_timed [1, 2, 3, 4] [1, 2, 3, 4]).cost -- 268

/-- Reading the head of a row costs at most four ticks. -/
theorem headEntry_timed_cost (row : List Entry) : (headEntry_timed row).cost ≤ 4 := by
  cases row <;> simp [headEntry_timed]

/-- Comparing two cached lengths costs six ticks. -/
theorem longer_timed_cost (a b : Entry) : (longer_timed a b).cost = 6 := by
  cases h : Nat.ble b.1 a.1 <;>
    simp [longer_timed, natBle_timed, h, TimeM.cost, TimeM.step, TimeM.seq, Bind.bind] <;> rfl

/-- The initial row costs five ticks per element of `ys`. -/
theorem initRow_timed_cost (ys : List Nat) : (initRow_timed ys).cost = 5 * ys.length + 6 := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp [initRow_timed] at ih ⊢
    omega

/-- One row update is linear in `ys`: each entry does O(1) work. -/
theorem step_timed_bound (x : Nat) (ys : List Nat) (prev : List Entry) :
    (step_timed x ys prev).cost ≤ 25 * ys.length + 6 := by
  induction ys generalizing prev with
  | nil => cases prev <;> simp [step_timed]
  | cons y ys ih =>
    cases prev with
    | nil => simp [step_timed]
    | cons p ps =>
      have restCost := ih ps
      have diagCost := headEntry_timed_cost ps
      have belowCost := headEntry_timed_cost (step x ys ps)
      have longerCost := longer_timed_cost (headEntry (step x ys ps)) p
      simp only [TimeM.cost] at restCost diagCost belowCost longerCost
      cases heads : Nat.beq x y <;>
        simp [step_timed, step_timed_value, headEntry_timed_value, heads] <;> omega

/-- `xs.length` row updates on top of the initial row. -/
theorem table_timed_bound (xs ys : List Nat) :
    (table_timed xs ys).cost ≤ xs.length * (25 * ys.length + 10) + 5 * ys.length + 10 := by
  induction xs with
  | nil =>
    have initCost := initRow_timed_cost ys
    simp only [TimeM.cost] at initCost
    simp [table_timed, initCost]
  | cons x xs ih =>
    have stepCost := step_timed_bound x ys (table xs ys)
    simp only [TimeM.cost] at ih stepCost
    simp [table_timed, table_timed_value]
    rw [Nat.succ_mul]
    omega

/-- The sharp bound: `O(xs.length * ys.length)`, with `+ 1`s for empty inputs. -/
theorem lcs_timed_bound (xs ys : List Nat) :
    (lcs_timed xs ys).cost ≤ 30 * (xs.length + 1) * (ys.length + 1) := by
  have tableCost := table_timed_bound xs ys
  have headCost := headEntry_timed_cost (table xs ys)
  simp only [TimeM.cost] at tableCost headCost
  simp [lcs_timed, table_timed_value]
  grind

/-- With `n = xs.length + ys.length ≥ 1`, `(xs.length + 1) * (ys.length + 1) ≤ (n + 1)² ≤ 4n²`. -/
theorem lcs_complexity : complexity lcs_timed := by
  refine ⟨120, 1, by decide, ?_⟩
  intro input
  change 1 ≤ input.1.length + input.2.length →
    (lcs_timed input.1 input.2).cost ≤ 120 * (input.1.length + input.2.length) ^ 2
  intro nonempty
  have costBound := lcs_timed_bound input.1 input.2
  generalize input.1.length = n at nonempty costBound
  generalize input.2.length = m at nonempty costBound
  have square : (n + 1) * (m + 1) ≤ 4 * (n + m) ^ 2 := by
    calc
      (n + 1) * (m + 1) ≤ (2 * (n + m)) * (2 * (n + m)) :=
        Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * (n + m) ^ 2 := by rw [Nat.mul_mul_mul_comm, Nat.pow_two]
  rw [Nat.mul_assoc] at costBound
  omega

end Algorithms.LCS.Impl
