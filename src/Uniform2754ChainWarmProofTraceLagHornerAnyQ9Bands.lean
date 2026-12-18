import Uniform2754ChainWarmProofTraceLagHornerPanel
import Uniform2754ChainWarmProofTraceLagHornerWideBatch9
import Uniform2754ChainWarmProofTraceCube16B7
import Uniform2754ChainWarmProofTraceCube16B8

namespace WarmCore.Intake.Light.Lag.Horner.Panel.L9
open WideCohort9
set_option maxHeartbeats 400000000
set_option exponentiation.threshold 1000000
set_option maxRecDepth 50000

def audit (d m k : Nat) :=
  (List.range (7-k)).all fun b =>
    (List.range (k+1)).all fun j =>
      (List.range (10-k-b)).all fun p =>
        decide (totalBand 9 6 k j b p m Cube16B7.data Cube16B8.data (table1 d) (table2 d) < 2^1472)

def owner (m : Nat) :=
  if m.testBit 0 then 0 else if m.testBit 1 then 1 else if m.testBit 2 then 2 else 3

def check (m : Nat) := (List.range 7).all (audit (owner m) m)
theorem safe1 : check 1 = true := by decide +kernel
theorem safe2 : check 2 = true := by decide +kernel
theorem safe3 : check 3 = true := by decide +kernel
theorem safe4 : check 4 = true := by decide +kernel
theorem safe5 : check 5 = true := by decide +kernel
theorem safe6 : check 6 = true := by decide +kernel
theorem safe7 : check 7 = true := by decide +kernel
theorem safe8 : check 8 = true := by decide +kernel
theorem safe9 : check 9 = true := by decide +kernel
theorem safe10 : check 10 = true := by decide +kernel
theorem safe11 : check 11 = true := by decide +kernel
theorem safe12 : check 12 = true := by decide +kernel
theorem safe13 : check 13 = true := by decide +kernel
theorem safe14 : check 14 = true := by decide +kernel
theorem safe15 : check 15 = true := by decide +kernel
