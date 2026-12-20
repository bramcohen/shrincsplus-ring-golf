import Uniform2754IncompleteWaveMarker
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
local instance : DecidableEq Role := Classical.typeDecidableEq _
variable {k : Fin 3} {B j d l : ℕ} {x r : Ticket} {bs : List Bool} {y : ℤ}

theorem extendMass (a : Role) (m : ℕ) :
    MassBound (fun w => w ∈ extensions a m none) (roleMass a) := by
  intro D h
  refine le_trans (sum_le_sum_of_subset_of_nonneg (show D ⊆ extensions a m none from
    fun _ hw => h _ hw) (fun _ _ _ => by unfold roleMass; positivity)) ?_
  simpa [roleMass,unitFee,tailPrice] using exSum (fun _ => (1,1)) false a m none

def MarkSnap (k : Fin 3) (B l : ℕ) (bs : List Bool) (j d : ℕ) (y : ℤ)
    (quiet : Bool) (a : Role) :=
  ∃ r x, bs = readBits r B (46-B) ∧ Partial.markAt (Event.path k x) (Event.path k r) j d y ∧
    (quiet = true → Event.turn x (j+1+d) = turnAt B (origin bs) (j+1+d)) ∧
    snapshotRole k B l r x = a

def markPrefix (B : ℕ) (bs : List Bool) (j d : ℕ) (y : ℤ) (quiet : Bool) :=
  appendBits (markHead B bs j d y) (if quiet then [turnAt B (origin bs) (j+1+d)] else [])

theorem markMass (lo : B ≤ j) (hi : j+1+d < 46) (early : B+l ≤ j+1+d)
    (quiet : Bool) :
    MassBound (MarkSnap k B l bs j d y quiet) (if quiet then 1/2 else 1) := by
  let a := markPrefix B bs j d y quiet
  have cost : (if quiet then (1:ℚ)/2 else 1) = roleMass a := by
    cases quiet <;> norm_num [a,markPrefix,roleMass,appendBits,markHead]
  rw [cost]
  apply padCover (k:=k) (B:=B) (d:=l) (extendMass a (46-(j+1+d+quiet.toNat)))
  rintro _ ⟨r,x,eq,m,q,rfl⟩
  refine ⟨snapshotRole k B (j+1-B+d) r x,?_,?_,r,x,rfl,?_⟩
  · rw [snapMark lo (by omega) eq m]
    let t := j+1+d+quiet.toNat
    have suffix := mem_image_of_mem (appendBits a) (wordsMem (readBitsOk x t (46-t)).1)
    change _ ∈ (words (46-t)).image (appendBits a)
    suffices e : appendBits (markHead B bs j d y) (readBits x (j+1+d) (46-(j+1+d))) =
        appendBits a (readBits x t (46-t)) by rw [e]; exact suffix
    unfold t a
    cases quiet
    · rfl
    rw [show 46-(j+1+d)=46-(j+1+d+1)+1 by omega,readBits,q rfl]
    rfl
  · simp only [snapshotRole]
    omega
  rw [show l+((snapshotRole k B (j+1-B+d) r x).lag-l)=j+1-B+d by
    simp only [snapshotRole]; omega]

#print axioms markMass
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
