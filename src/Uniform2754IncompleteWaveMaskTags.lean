import Uniform2754IncompleteWaveBandTags
import Uniform2754IncompleteWaveSlipCover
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
open _root_.Uniform2754.IncompleteSlots (slotsOf)

theorem slotTags (B i : ℕ) (pen : ℚ≥0) (good : Bool) (lo : 1 ≤ i) (hi : i ≤ 4) (b : ℕ) :
    (slotScheme capacity28 pen good i (B+i) 28 b).tagged B := by
  have outer := bandsTagged (inner:=false) B pen lo hi (by simp) b
  have zero : (Test.central i false (B+i)).tagged B := ⟨lo,hi,by simp,rfl⟩
  unfold slotScheme
  cases _root_.Uniform2754.IncompleteSlots.marks capacity28 pen false i (B+i) 28 b with
  | none => trivial
  | some P =>
    by_cases g : good ∧ i < 4
    · simp only [if_pos g]
      cases _root_.Uniform2754.IncompleteSlots.marks capacity28 pen true i (B+i) 28 b with
      | none => exact ⟨outer,zero⟩
      | some Q =>
        have inside := bandsTagged (inner:=true) B pen lo hi (fun _ => g.2) b
        have z : (Test.central i true (B+i)).tagged B := ⟨lo,hi,fun _ => g.2,rfl⟩
        exact ⟨outer,zero,fun _ => ⟨inside,z⟩⟩
    simp only [if_neg g]
    exact ⟨outer,zero⟩

theorem repairTags (B : ℕ) (pen : ℚ≥0) (good : Bool) (m a : ℕ) :
    (repairs capacity28 B 28 pen good m a).tagged B := by
  have small : ∀ i ∈ slotsOf m, i < 4 := by
    intro i h
    simp [slotsOf] at h
    exact h.1
  unfold repairs
  generalize slotsOf m = L at *
  induction L with
  | nil => trivial
  | cons i tail ih =>
    have hi := small i List.mem_cons_self
    rw [maskScheme,Scheme.tagged]
    refine ⟨ih (fun j m => small j (List.mem_cons_of_mem _ m)),?_⟩
    intro j
    rw [Nat.add_assoc B i 1]
    exact slotTags B (i+1) pen good (by omega) (by omega) _

theorem Stage.tags (u : Stage n) {B : ℕ} {pen : ℚ≥0} {z : Slip n}
    (h : z ∈ u.choices B pen) : z.tagged B := Scheme.slipTags (repairTags ..) h

#print axioms Stage.tags
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
