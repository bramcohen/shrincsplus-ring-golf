import Uniform2754IncompleteWaveRunMass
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
namespace EarlyCut
open Terminal
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {B : ℕ} {u : Run} {bs : List Bool} {w : Role}

def SurvSnap (k : Fin 3) (B : ℕ) (bs : List Bool) (u : Run) (w a : Role) :=
  ∃ r x, bs = readBits r B (46-B) ∧ Models (Event.path k x) (Event.path k r) B u ∧
    w.bits = readBits x (B+4) (46-(B+4)) ∧ snapshotRole k B 0 r x = a

theorem survivorMass (hi : B+4 ≤ 44) (live : survives u = true) :
    MassBound (SurvSnap k B bs u w) (bitCost u * roleMass w) := by
  let H := appendBits (runHead B bs B u) w.bits
  have cost : bitCost u * roleMass w = roleMass H := by
    simp only [H,roleMass,bitCost,appendBits,List.length_append,headSize,pow_add,
      one_div,inv_pow,mul_inv_rev,mul_comm]
  rw [cost]
  intro D h
  apply paddingLe (k:=k) (B:=B) (d:=0) (m:=(slotOf u).getD 0)
  intro a ha
  obtain ⟨r,x,eq,m,tail,rfl⟩ := h a ha
  have small : (slotOf u).getD 0 < 4 := by
    cases e : slotOf u with
    | none => decide
    | some j => exact slotSmall m.1 e
  have used : u ≠ .dark := by rintro rfl; contradiction
  refine ⟨by omega,r,x,rfl,?_⟩
  rw [Nat.zero_add,snapHead hi eq m used,suffixBits,endPosLive m.1 live,←tail]

#print axioms survivorMass
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
