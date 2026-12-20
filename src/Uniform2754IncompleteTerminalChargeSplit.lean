import Uniform2754IncompleteTerminalPrefixRows
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
namespace Ledger
variable (c : Ledger n) (B : ℕ) (S U : Finset (Fin n)) (p : ℕ → ℚ≥0 × ℚ≥0)

def ordinaryLabels :=
  if B = 36 then c.early ∪ c.last.arrivals else c.late

def firstRepairs := if B = 36 then c.first.repairs else ∅

def repairSet := c.firstRepairs B ∪ c.last.repairs

structure Partition : Prop where
  all : Parts S (c.ordinaryLabels B) (c.repairSet B ∪ c.freshSet B S)
  rest : Parts (c.repairSet B ∪ c.freshSet B S) (c.repairSet B) (c.freshSet B S)
  split : Disjoint (c.firstRepairs B) c.last.repairs

def repairMatch (e : Shape n) :=
  (∀ i ∈ c.firstRepairs B, e.2 i = c.first.shape.2 i) ∧
    ∀ i ∈ c.last.repairs, e.2 i = c.last.shape.2 i

theorem repairEq (e : Shape n) (eq : c.repairMatch B e)
    (dis : Disjoint (c.firstRepairs B) c.last.repairs) :
    rowFee p (c.repairSet B) U e = c.repairFees p B U := by
  rw [repairSet,rowFee,prod_union dis,repairFees]
  congr 1
  · rw [prod_congr rfl (show ∀ i ∈ c.firstRepairs B, unitFee p (decide (i ∈ U)) (e.2 i) =
        unitFee p (decide (i ∈ U)) (c.first.shape.2 i) from fun i hi => by rw [eq.1 i hi])]
    rw [firstRepairs]
    split <;> simp [rowFee]
  exact prod_congr rfl (fun i hi => by rw [eq.2 i hi])

theorem chargeSplit (e : Shape n) (sub : U ⊆ S) (len : e.1.length = 46-B)
    (hi : B ≤ 44) (sets : c.Partition B S) (eq : c.repairMatch B e) :
    turnCharge p U S e =
      (1 / 2^(44-B) : ℚ) * (rowFee p (c.ordinaryLabels B) U e *
        (c.repairFees p B U * (rowFee p (c.freshSet B S) U e / 4))) := by
  have all : turnCharge p U S e = (1 / 2^e.1.length : ℚ) * rowFee p S U e := by
    rw [turnCharge,rowFee,←prod_sdiff sub,mul_assoc]
    congr 1
    exact congrArg₂ (· * ·)
      (prod_congr rfl fun i h => by simp [(mem_sdiff.mp h).2])
      (prod_congr rfl fun i h => by simp [h])
  have piece : rowFee p S U e = rowFee p (c.ordinaryLabels B) U e *
      (rowFee p (c.repairSet B) U e * rowFee p (c.freshSet B S) U e) := by
    unfold rowFee
    conv_lhs => rw [sets.all.1,prod_union sets.all.2,prod_union sets.rest.2]
  rw [all,piece,c.repairEq B U p e eq sets.split,len,show 46-B=44-B+2 by omega,pow_add]
  ring

#print axioms chargeSplit
end Ledger
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
