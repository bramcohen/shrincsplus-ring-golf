import Uniform2754ChainLateProofPremium
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable (v : Population k n j x)

def extras := v.R.filter fun i => (v.d i).natAbs ≠ 1

theorem premiumSelection :
    ∃ keep ⊆ extras v, Set.InjOn (blockId v) (↑keep) ∧
      ∀ i ∈ extras v, ∃ a ∈ keep, blockId v a = blockId v i ∧ feeAt v i ≤ feeAt v a := by
  let B := (extras v).image (blockId v)
  let T := fun b => (extras v).filter (fun a => blockId v a = b)
  have sel (b : ℕ) (hb : b ∈ B) : ∃ a ∈ T b, ∀ i ∈ T b, feeAt v i ≤ feeAt v a := by
    obtain ⟨i,hi,e⟩ := mem_image.mp hb
    exact exists_max_image (T b) (feeAt v) ⟨i,mem_filter.mpr ⟨hi,e⟩⟩
  choose f hf best using sel
  let g := fun b : ↥B => f b.val b.property
  let keep := B.attach.image g
  have spec (b : ↥B) : g b ∈ extras v ∧ blockId v (g b) = b.val :=
    mem_filter.mp (hf b.val b.property)
  refine ⟨keep,?_,?_,?_⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact (spec b).1
  · intro a ha i hi e
    obtain ⟨b,_,rfl⟩ := mem_image.mp (show a ∈ keep from ha)
    obtain ⟨c,_,rfl⟩ := mem_image.mp (show i ∈ keep from hi)
    rw [(spec b).2,(spec c).2] at e
    exact congrArg g (Subtype.ext e)
  · intro i hi
    let b : ↥B := ⟨blockId v i,mem_image_of_mem _ hi⟩
    exact ⟨g b,mem_image_of_mem _ (mem_attach _ _),(spec b).2,
      best b.val b.property i (mem_filter.mpr ⟨hi,rfl⟩)⟩
#print axioms premiumSelection
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
