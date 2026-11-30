import VeriQuick.Instrumentation
import Mathlib.Tactic.Ring
import Algorithms.Horner.Correctness
import Algorithms.Horner.Complexity

/-!
Horner's method evaluates a polynomial with one multiplication and one addition
per coefficient, by nesting the powers of `x`:
`a₀ + a₁ x + ⋯ + aₙ xⁿ = a₀ + x * (a₁ + x * (⋯ + x * aₙ))`.
-/

open VeriQuick.TimeM
open Algorithms.Horner.Correctness
open Algorithms.Horner.Complexity

namespace Algorithms.Horner.Impl

/-- Horner's method: `a₀ + x * (a₁ + x * (⋯ + x * aₙ))`. -/
def horner : List Int → Int → Int
  | [], _ => 0
  | a :: cs, x => a + x * horner cs x

#instrument horner as horner_timed

#eval horner [1, 2, 3] 2 -- 17 = 1 + 2 * 2 + 3 * 2 ^ 2
#eval horner [] 5 -- 0

#eval horner_timed [] 2 -- (0, 2)
#eval horner_timed [1, 2, 3] 2 -- (17, 14)

/-! ## Correctness -/

/-- Raising every index by one multiplies the sum by `x`. -/
theorem sum_zipIdx_succ (cs : List Int) (x : Int) (k : Nat) :
    ((cs.zipIdx (k + 1)).map fun (a, i) => a * x ^ i).sum =
      x * ((cs.zipIdx k).map fun (a, i) => a * x ^ i).sum := by
  induction cs generalizing k with
  | nil => simp
  | cons a cs ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih]
    ring

/-- Factor `x` out of all terms but the constant one:
`a + a₁ x + ⋯ + aₙ xⁿ = a + x * (a₁ + ⋯ + aₙ xⁿ⁻¹)`. -/
theorem eval_cons (a : Int) (cs : List Int) (x : Int) :
    eval (a :: cs) x = a + x * eval cs x := by
  simp only [eval, List.zipIdx_cons, List.map_cons, List.sum_cons, sum_zipIdx_succ]
  ring

theorem horner_correct : Correct horner := by
  intro cs x
  induction cs with
  | nil => rfl
  | cons a cs ih => rw [horner, eval_cons, ih]

/-! ## Time complexity -/

/-- Each coefficient costs four ticks: the call, the match on the list, the
multiplication and the addition. The empty list costs two: the call and the
match. -/
theorem horner_timed_cost (cs : List Int) (x : Int) :
    (horner_timed cs x).cost = 4 * cs.length + 2 := by
  induction cs with
  | nil => simp [horner_timed]
  | cons a cs ih =>
    simp only [TimeM.cost] at ih
    simp [horner_timed, ih]
    omega

/-- For at least one coefficient, `4 * n + 2 ≤ 6 * n`.

Linear time is the best possible order: the value depends on every coefficient,
so every coefficient must be read. This lower bound is not proved here. -/
theorem horner_complexity : complexity horner_timed := by
  refine ⟨6, 1, by decide, ?_⟩
  rintro ⟨cs, x⟩
  change 1 ≤ cs.length → (horner_timed cs x).cost ≤ 6 * cs.length
  intro nonempty
  have cost := horner_timed_cost cs x
  omega

end Algorithms.Horner.Impl
