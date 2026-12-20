import Uniform2754IncompleteWavePlanTags
import Uniform2754IncompleteWaveLayout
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
open _root_.Uniform2754.IncompleteSlots (classes)

theorem bucketTags {i J : ℕ} {inner : Bool} (B : ℕ) (tail : ℤ)
    (lo : 1 ≤ i) (hi : i ≤ 4) (opt : inner = true → i < 4)
    (d m : ℕ) (low : 2+inner.toNat ≤ d) (top : d+m ≤ 9) :
    bandTags B i inner
      ((buckets (fun _ : Fin 0 => 0) ∅ (bandWeight inner i J tail) d m).map Prod.fst) d := by
  induction m generalizing d with
  | zero => trivial
  | succ m ih =>
    rw [buckets,List.map_cons,bandTags]
    exact ⟨fun _ => ⟨lo,hi,opt,low,by omega,rfl⟩,ih (d+1) (by omega) (by omega)⟩

theorem bandsTagged {i : ℕ} {inner : Bool} (B : ℕ) (pen : ℚ≥0)
    (lo : 1 ≤ i) (hi : i ≤ 4) (opt : inner = true → i < 4) (b : ℕ) :
    (bands capacity28 pen inner i (B+i) 28 b).tagged B := by
  let z := slotShape inner i (B+i) b
  have last : z.1 ≤ 8 := lastLe ..
  have h : bandTags B i inner (classes inner i z.1 z.2.2) (2+inner.toNat) := by
    rw [←stockLayout (fun _ : Fin 0 => 0) ∅ _ _ _ _ last]
    apply bucketTags B _ lo hi opt _ _ le_rfl
    have : inner.toNat ≤ 1 := by cases inner <;> decide
    omega
  rw [show 2+inner.toNat = (if inner then 3 else 2) by cases inner <;> rfl] at h
  exact planTags h pen z.2.1 28

#print axioms bandsTagged
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
