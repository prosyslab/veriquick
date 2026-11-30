import VeriQuick.Complexity

open VeriQuick.TimeM
open VeriQuick.Complexity

namespace Algorithms.MatrixChain.Complexity

/-- Cubic in the size of `dims`. -/
def Bound (n : Nat) : Nat := n ^ 3

def complexity (impl : Array Nat → TimeM Nat) : Prop :=
  Asymptotic impl (.some Bound)

end Algorithms.MatrixChain.Complexity
