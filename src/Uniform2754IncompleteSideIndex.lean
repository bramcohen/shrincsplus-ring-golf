import Uniform2754IncompleteSideNumbers

namespace Uniform2754.SideEval

def endpoint (j x : Nat) := (2*x+1)*2^(10-j)

def decode (b : Nat) := (10-(radius b).log2,b / radius b / 2)

def testIndex (j x : Nat) :=
  let b := endpoint j x
  decide (b < 2048 → decode b = (j,x) ∧ start b = (2*x-1)*2^(10-j))

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem indexCheck :
    (List.range 11).all (fun j => (List.range (2^j+1)).all (testIndex j)) = true := by
  decide +kernel

theorem indexOK (j x : Nat) (age : j < 11) (le : x ≤ 2^j) (small : endpoint j x < 2048) :
    decode (endpoint j x) = (j,x) ∧ start (endpoint j x) = (2*x-1)*2^(10-j) := by
  have row := List.all_eq_true.mp indexCheck j (List.mem_range.mpr age)
  have bit := List.all_eq_true.mp row x (List.mem_range.mpr (Nat.lt_succ_of_le le))
  unfold testIndex at bit
  dsimp only at bit
  exact (of_decide_eq_true bit) small

#print axioms indexOK
end Uniform2754.SideEval
