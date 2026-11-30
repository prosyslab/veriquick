import VeriQuick.Complexity

open VeriQuick.TimeM
open VeriQuick.Complexity

namespace Algorithms.Horner.Complexity

/-- A polynomial and the point at which it is evaluated. -/
structure Input where
  coeffs : List Int
  x : Int

/-- The size of an input is the number of coefficients. -/
instance : Size Input where
  size i := i.coeffs.length

/-- Linear bound in the number of coefficients. -/
def Bound (n : Nat) : Nat := n

/-- Instrumented Horner's method is `O(n)` in the number `n` of coefficients. -/
def complexity (impl : List Int → Int → TimeM Int) : Prop :=
  Asymptotic (fun (i : Input) => impl i.coeffs i.x) (.some Bound)

end Algorithms.Horner.Complexity
