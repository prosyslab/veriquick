import VeriQuick.Complexity
import Algorithms.ActivitySelection.Correctness

open VeriQuick.TimeM
open VeriQuick.Complexity
open Algorithms.ActivitySelection.Correctness

namespace Algorithms.ActivitySelection.Complexity

/-- We assume input is sorted by finish time, otherwise complexity would be O(nlogn). -/
def Bound (n : Nat) : Nat := n + 1

def complexity (impl : List Activity → TimeM (List Activity)) : Prop :=
  Asymptotic impl (.some Bound)

end Algorithms.ActivitySelection.Complexity
