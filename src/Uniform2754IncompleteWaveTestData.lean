import Uniform2754IncompleteWaveTestRule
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
open _root_.Uniform2754.IncompleteSlots (classes slotsOf)

def eligibleSlot (M : ℕ) (good : Bool) (i : ℕ) (inner : Bool) :=
  1 ≤ i ∧ i ≤ 4 ∧ i-1 ∈ slotsOf M ∧ (inner = true → good = true ∧ i < 4)

def Test.rated (B M : ℕ) (good : Bool) : Test → Prop
  | .central i inner date => eligibleSlot M good i inner ∧ date = B+i
  | .band i inner d wt _ => eligibleSlot M good i inner ∧ 2+inner.toNat ≤ d ∧
    ∃ b, let z := slotShape inner i (B+i) b
         d ≤ z.1 ∧ wt = bandWeight inner i z.1 z.2.2 d

variable {B M i : ℕ} {inner good : Bool}

theorem bucketData (B : ℕ) (ok : eligibleSlot M good i inner) (b d m : ℕ)
    (low : 2+inner.toNat ≤ d) (top : m = 0 ∨ d+m ≤ (slotShape inner i (B+i) b).1+1) :
    let z := slotShape inner i (B+i) b
    bandTests (Test.rated B M good) i inner
      ((buckets (fun _ : Fin 0 => 0) ∅ (bandWeight inner i z.1 z.2.2) d m).map Prod.fst) d := by
  induction m generalizing d with
  | zero => trivial
  | succ m ih =>
    dsimp only
    rw [buckets,List.map_cons,bandTests]
    exact ⟨fun _ => ⟨ok,low,b,by omega,rfl⟩,ih (d+1) (by omega) (by omega)⟩

theorem bandsData (B : ℕ) (pen : ℚ≥0) (ok : eligibleSlot M good i inner) (b : ℕ) :
    (bands capacity28 pen inner i (B+i) 28 b).ForTests (Test.rated B M good) := by
  let z := slotShape inner i (B+i) b
  have last : z.1 ≤ 8 := lastLe ..
  have h : bandTests (Test.rated B M good) i inner (classes inner i z.1 z.2.2) (2+inner.toNat) := by
    rw [←stockLayout (fun _ : Fin 0 => 0) ∅ _ _ _ _ last]
    apply bucketData B ok b _ _ le_rfl
    change _ ∨ _ ≤ z.1+1
    omega
  rw [show 2+inner.toNat = (if inner then 3 else 2) by cases inner <;> rfl] at h
  exact planTests h pen z.2.1 28

#print axioms bandsData
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
