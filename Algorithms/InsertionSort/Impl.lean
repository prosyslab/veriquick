import VeriQuick.Instrumentation
import Algorithms.InsertionSort.Correctness
import Algorithms.InsertionSort.Complexity

open Algorithms.InsertionSort.Correctness
open Algorithms.InsertionSort.Complexity

open VeriQuick.TimeM

namespace Algorithms.InsertionSort.Impl

/-- An opaque comparison. With an inline `x ≤ y`, the generated value-preservation proof
splits the guard and fails to match the two branches (same issue as `natBle` in
ActivitySelection). -/
def intLe (a b : Int) : Bool := if a ≤ b then true else false

#instrument intLe as intLe_timed

theorem intLe_iff {a b : Int} : intLe a b = true ↔ a ≤ b := by simp [intLe]

/-- Insert `x` before the first element that is not smaller than it. -/
def insert (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if intLe x y then x :: y :: ys else y :: insert x ys

/-- Sort the tail, then insert the head into it. -/
def insertionSort : List Int → List Int
  | [] => []
  | x :: xs => insert x (insertionSort xs)

#eval insertionSort [3, 1, 4, 1, 5, 9, 2, 6]

#instrument insert as insert_timed
#instrument insertionSort as insertionSort_timed

#eval (insertionSort_timed [1, 2, 3, 4, 5, 6, 7, 8]).cost -- 86: sorted input, each insert stops at once
#eval (insertionSort_timed [8, 7, 6, 5, 4, 3, 2, 1]).cost -- 275: reversed input, each insert walks to the end

/-! ## Correctness -/

theorem insert_perm (x : Int) (xs : List Int) : (insert x xs).Perm (x :: xs) := by
  induction xs with
  | nil => simp [insert]
  | cons y ys ih =>
    cases h : intLe x y
    · simp only [insert, h, Bool.false_eq_true, ite_false]
      exact (ih.cons y).trans (List.Perm.swap x y ys)
    · simp [insert, h]

theorem insert_sorted (x : Int) (xs : List Int) (sorted : Sorted xs) :
    Sorted (insert x xs) := by
  induction xs with
  | nil => simp [insert, Sorted]
  | cons y ys ih =>
    simp only [Sorted, List.pairwise_cons] at sorted
    by_cases h : x ≤ y
    · have hb : intLe x y = true := intLe_iff.mpr h
      simp only [insert, hb, ite_true, Sorted, List.pairwise_cons, List.mem_cons]
      refine ⟨?_, sorted.1, sorted.2⟩
      rintro z (rfl | mem)
      · exact h
      · exact Int.le_trans h (sorted.1 z mem)
    · have hb : intLe x y = false := by simpa [intLe] using h
      simp only [insert, hb, Bool.false_eq_true, ite_false, Sorted, List.pairwise_cons]
      refine ⟨?_, ih sorted.2⟩
      intro z mem
      rcases List.mem_cons.mp ((insert_perm x ys).mem_iff.mp mem) with rfl | mem
      · omega
      · exact sorted.1 z mem

theorem insertionSort_correct : Correct insertionSort := by
  intro xs
  induction xs with
  | nil => simp [insertionSort, Sorted]
  | cons x xs ih =>
    exact ⟨insert_sorted x _ ih.1, (insert_perm x _).trans (ih.2.cons x)⟩

/-! ## Complexity -/

theorem length_insert (x : Int) (xs : List Int) : (insert x xs).length = xs.length + 1 :=
  (insert_perm x xs).length_eq

theorem length_insertionSort (xs : List Int) : (insertionSort xs).length = xs.length :=
  (insertionSort_correct xs).2.length_eq

/-- Inserting into a list of length `m` walks over at most `m` elements. -/
theorem insert_timed_bound (x : Int) (xs : List Int) :
    (insert_timed x xs).cost ≤ 10 * xs.length + 10 := by
  induction xs with
  | nil => simp [insert_timed]
  | cons y ys ih =>
    simp only [TimeM.cost] at ih
    cases h : VeriQuick.Instrumentation.intLe x y <;> simp [insert_timed, intLe_timed, h] <;> omega

/-- `n` insertions into lists of length less than `n`. -/
theorem insertionSort_timed_bound (xs : List Int) :
    (insertionSort_timed xs).cost ≤ 10 * xs.length * (xs.length + 1) + 10 := by
  induction xs with
  | nil => simp [insertionSort_timed]
  | cons x xs ih =>
    have insertCost := insert_timed_bound x (insertionSort xs)
    rw [length_insertionSort] at insertCost
    simp only [TimeM.cost] at ih insertCost
    simp [insertionSort_timed, insertionSort_timed_value]
    simp only [Nat.mul_add, Nat.add_mul] at ih ⊢
    omega

/-- For `n ≥ 1`, `10 n (n + 1) + 10 ≤ 30 n²`. -/
theorem insertionSort_complexity : complexity insertionSort_timed := by
  refine ⟨30, 1, by decide, ?_⟩
  intro xs
  change 1 ≤ xs.length → (insertionSort_timed xs).cost ≤ 30 * xs.length ^ 2
  intro nonempty
  have costBound := insertionSort_timed_bound xs
  generalize xs.length = n at nonempty costBound
  rw [Nat.pow_two]
  have square : n ≤ n * n := Nat.le_mul_self n
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at costBound

  omega

end Algorithms.InsertionSort.Impl
