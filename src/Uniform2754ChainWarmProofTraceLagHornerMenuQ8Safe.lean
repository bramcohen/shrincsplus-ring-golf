import Uniform2754ChainWarmProofTraceLagHornerPanel
import Uniform2754ChainWarmProofTraceLagHornerWideBatch8
import Uniform2754ChainWarmProofTraceCube16B7
import Uniform2754ChainWarmProofTraceCube16B8
namespace WarmCore.Intake.Light.Lag.Horner.Panel
open WideCohort8
set_option maxHeartbeats 400000000
set_option exponentiation.threshold 1000000
set_option maxRecDepth 50000
def audit8 (d m k : Nat) :=
  (List.range (6-k)).all fun b =>
    (List.range (k+1)).all fun j =>
      (List.range (9-k-b)).all fun p =>
        decide (totalBand 8 5 k j b p m Cube16B7.data Cube16B8.data (table1 d) (table2 d) < 2^1472)

def owner8 (m : Nat) :=
  if m.testBit 0 then 0 else if m.testBit 1 then 1 else if m.testBit 2 then 2 else 3

def check8 (m : Nat) := (List.range 6).all (audit8 (owner8 m) m)
theorem safe1 : check8 1 = true := by decide +kernel
#print axioms safe1
