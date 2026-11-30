/-!
A polynomial `a₀ + a₁ x + ⋯ + aₙ xⁿ` is given by its integer coefficients
`[a₀, a₁, …, aₙ]`, lowest degree first. The empty list is the zero polynomial.
-/

namespace Algorithms.Horner.Correctness

/-- The value of the polynomial with coefficients `cs` at `x`: the sum of
`aᵢ * x ^ i` over the coefficients `aᵢ` of `cs` and their indices `i`. -/
def eval (cs : List Int) (x : Int) : Int :=
  (cs.zipIdx.map fun (a, i) => a * x ^ i).sum

/-- An implementation is correct when it returns the value of the polynomial
with coefficients `cs` at every point `x`. -/
def Correct (impl : List Int → Int → Int) : Prop :=
  ∀ cs x, impl cs x = eval cs x

end Algorithms.Horner.Correctness
