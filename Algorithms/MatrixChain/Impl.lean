import VeriQuick.Instrumentation
import Algorithms.MatrixChain.Correctness
import Algorithms.MatrixChain.Complexity

/-!
Matrix-chain multiplication
- Input: an array `dims` of length `n + 1`.
  For each `i < n`, the `i`-th matrix has dimensions `dims[i] × dims[i + 1]`.
- Output: the minimum cost of multiplying all matrices, in scalar multiplications.
- Table `m`: for `i < j`, `entry dims m i j` is filled with the minimum cost for the `i`-th to `(j - 1)`-th matrices.
-/

open VeriQuick.TimeM
open Algorithms.MatrixChain.Correctness
open Algorithms.MatrixChain.Complexity

namespace Algorithms.MatrixChain.Impl

/-- `a < b`, wrapped so that `#instrument` succeeds. -/
def natLt (a b : Nat) : Bool := Nat.ble (a + 1) b

#instrument natLt as natLt_timed

theorem natLt_iff {a b : Nat} : natLt a b = true ↔ a < b := by
  simp only [natLt, Nat.ble_eq]
  omega

/-- Position of the entry of the chain from `i` to `j` in `m`. -/
def index (dims : Array Nat) (i j : Nat) : Nat := i * dims.size + j

#instrument index as index_timed

/-- Entry of the chain from `i` to `j` in `m`. -/
def entry (dims m : Array Nat) (i j : Nat) : Nat := m.getD (index dims i j) 0

#instrument entry as entry_timed

/-- Cost of the chain from `i` to `j` split at `k`, with the costs of the two parts from `m`. -/
def splitCost (dims m : Array Nat) (i k j : Nat) : Nat :=
  entry dims m i k + entry dims m k j + dims.getD i 0 * dims.getD k 0 * dims.getD j 0

#instrument splitCost as splitCost_timed

/-- Minimum `splitCost` over the split points `i + 1, …, j - 1`. -/
def minSplitCost (dims m : Array Nat) (i j : Nat) : Nat :=
  go (i + 1)
where
  go (k : Nat) : Nat :=
    if h : natLt (k + 1) j then min (splitCost dims m i k j) (go (k + 1))
    else splitCost dims m i k j
  termination_by j - k
  decreasing_by have := natLt_iff.1 h; omega

#instrument minSplitCost.go as minSplitCost.go_timed
#instrument minSplitCost as minSplitCost_timed

/-- Fill the chains of length `len`. -/
def fillChains (dims m : Array Nat) (len : Nat) : Array Nat :=
  go m 0
where
  go (m : Array Nat) (i : Nat) : Array Nat :=
    if h : natLt (i + len) dims.size then
      let cost := minSplitCost dims m i (i + len)
      go (m.set! (index dims i (i + len)) cost) (i + 1)
    else m
  termination_by dims.size - i
  decreasing_by have := natLt_iff.1 h; omega

#instrument fillChains.go as fillChains.go_timed
#instrument fillChains as fillChains_timed

/-- Compute the table `m`. -/
def fillTable (dims : Array Nat) : Array Nat :=
  go (Array.replicate (dims.size * dims.size) 0) 2
where
  go (m : Array Nat) (len : Nat) : Array Nat :=
    if h : natLt len dims.size then go (fillChains dims m len) (len + 1) else m
  termination_by dims.size - len
  decreasing_by have := natLt_iff.1 h; omega

#instrument fillTable.go as fillTable.go_timed
#instrument fillTable as fillTable_timed

/-- Minimum cost of multiplying all the matrices. -/
def matrixChain (dims : Array Nat) : Nat :=
  entry dims (fillTable dims) 0 (dims.size - 1)

#instrument matrixChain as matrixChain_timed

#eval matrixChain #[1, 2] -- 0
#eval matrixChain #[1, 2, 3] -- 1·2·3 = 6
#eval matrixChain #[1, 2, 3, 4] -- 1·2·3 + 1·3·4 = 18
#eval matrixChain #[4, 3, 2, 1] -- 3·2·1 + 4·3·1 = 18

theorem obtainable_lt {dims : Array Nat} {i j cost : Nat} (h : Obtainable dims i j cost) :
    i < j ∧ j < dims.size := by
  induction h with
  | single h => omega
  | split _ _ ih₁ ih₂ => omega

theorem entry_set! {dims m : Array Nat} {i j i' j' v : Nat} (hm : m.size = dims.size * dims.size)
    (hi : i < dims.size) (hj : j < dims.size) (hj' : j' < dims.size) :
    entry dims (m.set! (index dims i j) v) i' j' =
      if i = i' ∧ j = j' then v else entry dims m i' j' := by
  have hw : 0 < dims.size := by omega
  have hlt : index dims i j < m.size := by
    have := Nat.mul_le_mul_right dims.size (show i + 1 ≤ dims.size by omega)
    rw [Nat.add_one_mul] at this
    simp only [index]
    omega
  unfold entry
  split
  · obtain ⟨rfl, rfl⟩ := ‹i = i' ∧ j = j'›
    simp [Array.getD_eq_getD_getElem?, hlt]
  · have hne : index dims i j ≠ index dims i' j' := by
      intro h
      have hdiv := congrArg (· / dims.size) h
      have hmod := congrArg (· % dims.size) h
      simp only [index, Nat.mul_comm i dims.size, Nat.mul_comm i' dims.size, Nat.mul_add_div hw,
        Nat.mul_add_mod, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj', Nat.mod_eq_of_lt hj,
        Nat.mod_eq_of_lt hj'] at hdiv hmod
      omega
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne hne]

/-- If the entries of the chains from `i` to `k` and from `k` to `j` are `Optimal`,
`splitCost` is the minimum `Obtainable` cost of the chain from `i` to `j` split at `k`. -/
theorem splitCost_optimal {dims m : Array Nat} {i k j : Nat}
    (hik : Optimal dims i k (entry dims m i k))
    (hkj : Optimal dims k j (entry dims m k j)) :
    Obtainable dims i j (splitCost dims m i k j) ∧
    ∀ cost_ik cost_kj, Obtainable dims i k cost_ik → Obtainable dims k j cost_kj →
      splitCost dims m i k j ≤ cost_ik + cost_kj + dims[i]! * dims[k]! * dims[j]! := by
  have hcost : splitCost dims m i k j =
      entry dims m i k + entry dims m k j + dims[i]! * dims[k]! * dims[j]! := by
    simp [splitCost, Array.getElem!_eq_getD]
  rw [hcost]
  refine ⟨.split hik.1 hkj.1, fun cost_ik cost_kj hcost_ik hcost_kj => ?_⟩
  have := hik.2 cost_ik hcost_ik
  have := hkj.2 cost_kj hcost_kj
  omega

/-- If, for every split point `k'`, the entries of the chains from `i` to `k'` and from `k'` to `j` are `Optimal`,
`go k` is the minimum `Obtainable` cost of the chain from `i` to `j` split at one of `k, …, j - 1`. -/
theorem minSplitCost_go_optimal (dims m : Array Nat) (i j k : Nat)
    (hsub : ∀ k', i < k' → k' < j →
      Optimal dims i k' (entry dims m i k') ∧
      Optimal dims k' j (entry dims m k' j)) :
    i < k → k < j →
    Obtainable dims i j (minSplitCost.go dims m i j k) ∧
    ∀ k' cost_ik cost_kj, k ≤ k' → k' < j →
      Obtainable dims i k' cost_ik → Obtainable dims k' j cost_kj →
      minSplitCost.go dims m i j k ≤ cost_ik + cost_kj + dims[i]! * dims[k']! * dims[j]! := by
  fun_induction minSplitCost.go dims m i j k with
  | case1 k h ih =>
    intro hik hkj
    rw [natLt_iff] at h
    have ⟨hobt, hle⟩ := splitCost_optimal (hsub k hik hkj).1 (hsub k hik hkj).2
    have ⟨ihobt, ihle⟩ := ih (by omega) h
    refine ⟨?_, fun k' cost_ik cost_kj h₁ h₂ hcost_ik hcost_kj => ?_⟩
    · rcases Nat.le_total (splitCost dims m i k j) (minSplitCost.go dims m i j (k + 1)) with
        hmin | hmin
      · rw [Nat.min_eq_left hmin]
        exact hobt
      · rw [Nat.min_eq_right hmin]
        exact ihobt
    · rcases Nat.lt_or_eq_of_le h₁ with h₁ | rfl
      · exact Nat.le_trans (Nat.min_le_right _ _)
          (ihle k' cost_ik cost_kj h₁ h₂ hcost_ik hcost_kj)
      · exact Nat.le_trans (Nat.min_le_left _ _) (hle cost_ik cost_kj hcost_ik hcost_kj)
  | case2 k h =>
    intro hik hkj
    rw [natLt_iff] at h
    have ⟨hobt, hle⟩ := splitCost_optimal (hsub k hik hkj).1 (hsub k hik hkj).2
    refine ⟨hobt, fun k' cost_ik cost_kj h₁ h₂ hcost_ik hcost_kj => ?_⟩
    obtain rfl : k' = k := by omega
    exact hle cost_ik cost_kj hcost_ik hcost_kj

/-- If, for every split point `k'`, the entries of the chains from `i` to `k'` and from `k'` to `j` are `Optimal`,
`minSplitCost` is `Optimal` for the chain from `i` to `j`. -/
theorem minSplitCost_optimal (dims m : Array Nat) (i j : Nat) (hij : i + 1 < j)
    (hsub : ∀ k', i < k' → k' < j →
      Optimal dims i k' (entry dims m i k') ∧
      Optimal dims k' j (entry dims m k' j)) :
    Optimal dims i j (minSplitCost dims m i j) := by
  have ⟨hobt, hle⟩ := minSplitCost_go_optimal dims m i j (i + 1) hsub (by omega) (by omega)
  refine ⟨hobt, fun other h => ?_⟩
  cases h with
  | single => omega
  | @split _ k _ cost_ik cost_kj hcost_ik hcost_kj =>
    exact hle k cost_ik cost_kj (obtainable_lt hcost_ik).1 (obtainable_lt hcost_kj).1
      hcost_ik hcost_kj

/-- In `m`, the entry of every chain shorter than `len` is `Optimal`. -/
def Filled (dims m : Array Nat) (len : Nat) : Prop :=
  m.size = dims.size * dims.size ∧
  ∀ i j, i < j → j < dims.size → j - i < len →
    Optimal dims i j (entry dims m i j)

/-- If the entries of the chains of length `len` that start before `i` are `Optimal`,
`go m i` turns `Filled` for `len` into `Filled` for `len + 1`. -/
theorem fillChains_go_filled (dims : Array Nat) (len : Nat) (hlen : 2 ≤ len) (m : Array Nat)
    (i : Nat) : Filled dims m len →
    (∀ i', i' < i → i' + len < dims.size →
      Optimal dims i' (i' + len) (entry dims m i' (i' + len))) →
    Filled dims (fillChains.go dims len m i) (len + 1) := by
  fun_induction fillChains.go dims len m i with
  | case1 m i h cost ih =>
    intro ⟨hsize, hopt⟩ hcur
    rw [natLt_iff] at h
    apply ih
    · refine ⟨by simp [hsize], fun i' j hij hj hl => ?_⟩
      rw [entry_set! hsize (by omega) h hj]
      split
      · omega
      · exact hopt i' j hij hj hl
    · intro i' hi' hj
      rw [entry_set! hsize (by omega) h hj]
      split
      · obtain ⟨hii, -⟩ := ‹i = i' ∧ i + len = i' + len›
        subst hii
        exact minSplitCost_optimal dims m i (i + len) (by omega) fun k hk₁ hk₂ =>
          ⟨hopt i k hk₁ (by omega) (by omega), hopt k (i + len) hk₂ h (by omega)⟩
      · exact hcur i' (by omega) hj
  | case2 m i h =>
    intro ⟨hsize, hopt⟩ hcur
    rw [natLt_iff] at h
    refine ⟨hsize, fun i' j hij hj hl => ?_⟩
    rcases Nat.lt_or_ge (j - i') len with hl | hl
    · exact hopt i' j hij hj hl
    · obtain rfl : j = i' + len := by omega
      exact hcur i' (by omega) hj

/-- `fillChains` turns `Filled` for `len` into `Filled` for `len + 1`. -/
theorem fillChains_filled (dims m : Array Nat) (len : Nat) (hlen : 2 ≤ len)
    (hm : Filled dims m len) : Filled dims (fillChains dims m len) (len + 1) := by
  have base : ∀ i', i' < 0 → i' + len < dims.size →
      Optimal dims i' (i' + len) (entry dims m i' (i' + len)) := fun _ h => by omega
  exact fillChains_go_filled dims len hlen m 0 hm base

/-- `go m len` turns `Filled` for `len` into `Filled` for `dims.size`. -/
theorem fillTable_go_filled (dims m : Array Nat) (len : Nat) :
    2 ≤ len → Filled dims m len → Filled dims (fillTable.go dims m len) dims.size := by
  fun_induction fillTable.go dims m len with
  | case1 m len h ih =>
    intro hlen hm
    exact ih (by omega) (fillChains_filled dims m len hlen hm)
  | case2 m len h =>
    intro hlen ⟨hsize, hopt⟩
    rw [natLt_iff] at h
    exact ⟨hsize, fun i j hij hj _ => hopt i j hij hj (by omega)⟩

/-- In `fillTable dims`, the entry of every chain is `Optimal`. -/
theorem fillTable_filled (dims : Array Nat) : Filled dims (fillTable dims) dims.size := by
  have base : Filled dims (Array.replicate (dims.size * dims.size) 0) 2 := by
    refine ⟨by simp, fun i j hij hj hl => ?_⟩
    obtain rfl : j = i + 1 := by omega
    have : entry dims (Array.replicate (dims.size * dims.size) 0) i (i + 1) = 0 := by
      simp [entry, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split <;> rfl
    rw [this]
    exact ⟨.single hj, fun _ _ => Nat.zero_le _⟩
  exact fillTable_go_filled dims _ 2 (Nat.le_refl 2) base

/-- `matrixChain` is `Correct`. -/
theorem matrixChain_correct : Correct matrixChain := by
  intro dims hsize
  exact (fillTable_filled dims).2 0 (dims.size - 1) (by omega) (by omega) (by omega)

theorem natLt_timed_cost (a b : Nat) : (natLt_timed a b).2 = 3 := rfl

theorem index_timed_cost (dims : Array Nat) (i j : Nat) : (index_timed dims i j).2 = 4 := rfl

theorem entry_timed_cost (dims m : Array Nat) (i j : Nat) : (entry_timed dims m i j).2 = 6 := rfl

theorem splitCost_timed_cost (dims m : Array Nat) (i k j : Nat) :
    (splitCost_timed dims m i k j).2 = 20 := rfl

theorem minSplitCost_go_cost (dims m : Array Nat) (i j k : Nat) :
    (minSplitCost.go_timed dims m i j k).cost ≤ 28 * (j - k) + 26 := by
  have hcert (k : Nat) :
      (minSplitCost.go_timed_certified dims m i j k).1 = minSplitCost.go_timed dims m i j k := rfl
  fun_induction minSplitCost.go dims m i j k with
  | case1 k h ih =>
    rw [minSplitCost.go_timed_eq_def]
    simp [VeriQuick.Instrumentation.WF.seqEq, natLt_timed_value, natLt_timed_cost,
      splitCost_timed_cost, hcert, h]
    simp only [TimeM.cost] at ih
    rw [natLt_iff] at h
    omega
  | case2 k h =>
    rw [minSplitCost.go_timed_eq_def]
    simp [VeriQuick.Instrumentation.WF.seqEq, natLt_timed_value, natLt_timed_cost,
      splitCost_timed_cost, h]

theorem minSplitCost_cost (dims m : Array Nat) (i j : Nat) :
    (minSplitCost_timed dims m i j).cost ≤ 28 * (j - i) + 28 := by
  have := minSplitCost_go_cost dims m i j (i + 1)
  simp [minSplitCost_timed] at this ⊢
  omega

theorem fillChains_go_cost (dims : Array Nat) (len : Nat) (m : Array Nat) (i : Nat) :
    (fillChains.go_timed dims len m i).cost ≤ (dims.size - i) * (28 * dims.size + 70) + 10 := by
  have hcert (m : Array Nat) (i : Nat) :
      (fillChains.go_timed_certified dims len ⟨m, i⟩).1 = fillChains.go_timed dims len m i := rfl
  fun_induction fillChains.go dims len m i with
  | case1 m i h cost ih =>
    rw [fillChains.go_timed_eq_def]
    simp [VeriQuick.Instrumentation.WF.seqEq, natLt_timed_value, natLt_timed_cost,
      hcert, minSplitCost_timed_value, index_timed_value, index_timed_cost, h]
    simp only [cost, Array.set!_eq_setIfInBounds, TimeM.cost] at ih
    rw [natLt_iff] at h
    have hsplit := minSplitCost_cost dims m i (i + len)
    simp only [TimeM.cost] at hsplit
    have hstep : (dims.size - i) * (28 * dims.size + 70) =
        (dims.size - (i + 1)) * (28 * dims.size + 70) + (28 * dims.size + 70) := by
      rw [show dims.size - i = dims.size - (i + 1) + 1 by omega, Nat.add_one_mul]
    omega
  | case2 m i h =>
    rw [fillChains.go_timed_eq_def]
    simp [VeriQuick.Instrumentation.WF.seqEq, natLt_timed_value, natLt_timed_cost, h]

theorem fillChains_cost (dims m : Array Nat) (len : Nat) :
    (fillChains_timed dims m len).cost ≤ dims.size * (28 * dims.size + 70) + 11 := by
  have := fillChains_go_cost dims len m 0
  simp [fillChains_timed] at this ⊢
  omega

theorem fillTable_go_cost (dims m : Array Nat) (len : Nat) :
    (fillTable.go_timed dims m len).cost ≤
      (dims.size - len) * (dims.size * (28 * dims.size + 70) + 30) + 10 := by
  have hcert (m : Array Nat) (len : Nat) :
      (fillTable.go_timed_certified dims ⟨m, len⟩).1 = fillTable.go_timed dims m len := rfl
  fun_induction fillTable.go dims m len with
  | case1 m len h ih =>
    rw [fillTable.go_timed_eq_def]
    simp [VeriQuick.Instrumentation.WF.seqEq, natLt_timed_value, natLt_timed_cost,
      hcert, fillChains_timed_value, h]
    simp only [TimeM.cost] at ih
    rw [natLt_iff] at h
    have hfill := fillChains_cost dims m len
    simp only [TimeM.cost] at hfill
    have hstep : (dims.size - len) * (dims.size * (28 * dims.size + 70) + 30) =
        (dims.size - (len + 1)) * (dims.size * (28 * dims.size + 70) + 30) +
          (dims.size * (28 * dims.size + 70) + 30) := by
      rw [show dims.size - len = dims.size - (len + 1) + 1 by omega, Nat.add_one_mul]
    omega
  | case2 m len h =>
    rw [fillTable.go_timed_eq_def]
    simp [VeriQuick.Instrumentation.WF.seqEq, natLt_timed_value, natLt_timed_cost, h]

theorem fillTable_cost (dims : Array Nat) :
    (fillTable_timed dims).cost ≤
      dims.size * dims.size + (dims.size - 2) * (dims.size * (28 * dims.size + 70) + 30) + 15 := by
  have := fillTable_go_cost dims (Array.replicate (dims.size * dims.size) 0) 2
  simp [fillTable_timed] at this ⊢
  omega

theorem matrixChain_cost (dims : Array Nat) :
    (matrixChain_timed dims).cost ≤
      dims.size * dims.size + (dims.size - 2) * (dims.size * (28 * dims.size + 70) + 30) + 25 := by
  have := fillTable_cost dims
  simp [matrixChain_timed, entry_timed_cost] at this ⊢
  omega

theorem matrixChain_complexity : complexity matrixChain_timed := by
  refine ⟨154, 1, by decide, fun dims => ?_⟩
  change 1 ≤ dims.size → (matrixChain_timed dims).cost ≤ 154 * dims.size ^ 3
  intro hsize
  have hcost := matrixChain_cost dims
  have hle : (dims.size - 2) * (dims.size * (28 * dims.size + 70) + 30) ≤
      dims.size * (dims.size * (28 * dims.size + 70) + 30) := Nat.mul_le_mul_right _ (by omega)
  have hexpand : dims.size * (dims.size * (28 * dims.size + 70) + 30) =
      28 * dims.size ^ 3 + 70 * dims.size ^ 2 + 30 * dims.size := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm]
  have hsquare : dims.size * dims.size = dims.size ^ 2 := (Nat.pow_two _).symm
  have h12 : dims.size ^ 1 ≤ dims.size ^ 2 := Nat.pow_le_pow_right hsize (by decide)
  have h23 : dims.size ^ 2 ≤ dims.size ^ 3 := Nat.pow_le_pow_right hsize (by decide)
  have h03 : dims.size ^ 0 ≤ dims.size ^ 3 := Nat.pow_le_pow_right hsize (by decide)
  simp only [Nat.pow_one, Nat.pow_zero] at h12 h03
  omega

end Algorithms.MatrixChain.Impl
