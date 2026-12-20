import Uniform2754IncompleteWaveTestData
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

theorem slotData {i M : ℕ} {good : Bool} (B : ℕ) (pen : ℚ≥0)
    (ok : eligibleSlot M good i false) (b : ℕ) :
    (slotScheme capacity28 pen good i (B+i) 28 b).ForTests (Test.rated B M good) := by
  have outer := bandsData B pen ok b
  have zero : (Test.central i false (B+i)).rated B M good := ⟨ok,rfl⟩
  unfold slotScheme
  cases _root_.Uniform2754.IncompleteSlots.marks capacity28 pen false i (B+i) 28 b with
  | none => trivial
  | some P =>
    by_cases g : good ∧ i < 4
    · simp only [if_pos g]
      cases _root_.Uniform2754.IncompleteSlots.marks capacity28 pen true i (B+i) 28 b with
      | none => exact ⟨outer,zero⟩
      | some Q =>
        have opt : eligibleSlot M good i true := ⟨ok.1,ok.2.1,ok.2.2.1,fun _ => g⟩
        exact ⟨outer,zero,fun _ => ⟨bandsData B pen opt b,opt,rfl⟩⟩
    simp only [if_neg g]
    exact ⟨outer,zero⟩

theorem repairData (B : ℕ) (pen : ℚ≥0) (good : Bool) (M a : ℕ) :
    (repairs capacity28 B 28 pen good M a).ForTests (Test.rated B M good) := by
  suffices h : ∀ L : List ℕ, (∀ i ∈ L, i ∈ slotsOf M) →
      (maskScheme (fun i p => slotScheme capacity28 pen good (i+1) (B+i+1) 28 p) L a).ForTests
        (Test.rated B M good) from h _ (fun _ m => m)
  intro L
  induction L with
  | nil => intro; trivial
  | cons i tail ih =>
    intro sub
    have m := sub i List.mem_cons_self
    have hi : i < 4 := by simp [slotsOf] at m; exact m.1
    rw [maskScheme,Scheme.ForTests]
    refine ⟨ih (fun j h => sub j (List.mem_cons_of_mem _ h)),?_⟩
    intro j
    rw [Nat.add_assoc B i 1]
    exact slotData B pen ⟨by omega,by omega,by simpa using m,by simp⟩ _

theorem Stage.rated (u : Stage n) {B : ℕ} {pen : ℚ≥0} {z : Slip n}
    (h : z ∈ u.choices B pen) :
    z.fits (fun t _ => t.rated B u.M u.good) := Scheme.slipTests (repairData ..) h

#print axioms Stage.rated
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
