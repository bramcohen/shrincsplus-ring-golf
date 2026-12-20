import Uniform2754IncompleteWaveRunHead
import Uniform2754IncompleteWavePadCover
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
variable {k : Fin 3} {B : ℕ} {bs : List Bool} {u : Run}

def RunSnap (k : Fin 3) (B : ℕ) (bs : List Bool) (u : Run) (a : Role) :=
  ∃ r x, bs = readBits r B (46-B) ∧ Models (Event.path k x) (Event.path k r) B u ∧
    snapshotRole k B 0 r x = a

theorem runMass (hi : B+4 ≤ 44) (used : u ≠ .dark) :
    MassBound (RunSnap k B bs u) (bitCost u) := by
  let H := runHead B bs B u
  let T := extensions H (46-endPos B u) none
  have base : MassBound (fun w => w ∈ T) (bitCost u) := by
    intro D h
    refine le_trans (sum_le_sum_of_subset_of_nonneg (show D ⊆ T from fun _ m => h _ m)
      (fun _ _ _ => by unfold roleMass; positivity)) ?_
    have f := exSum (fun _ => (1,1)) false H (46-endPos B u) none
    simpa [roleMass,T,H,unitFee,headSize,tailPrice,bitCost,inv_pow,one_div] using f
  apply padCover (k:=k) (B:=B) (d:=0) base
  rintro _ ⟨r,x,eq,m,rfl⟩
  let i := (slotOf u).getD 0
  have small : i < 4 := by
    unfold i
    cases h : slotOf u with
    | none => decide
    | some j => exact slotSmall m.1 h
  refine ⟨snapshotRole k B i r x,?_,?_,r,x,rfl,?_⟩
  · rw [show i = (slotOf u).getD 0 by rfl,snapHead hi eq m used]
    exact exMem H x B u
  · simp only [snapshotRole,tsub_zero]
    omega
  simp [snapshotRole]

#print axioms runMass
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
