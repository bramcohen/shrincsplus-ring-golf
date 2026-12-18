import Uniform2754ChainLateProofFirst
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

structure Profile where
  recent : ℕ
  high : ℕ
  mid : ℕ
deriving DecidableEq

def Profile.rate (p : Profile) (i : ℕ) : ℚ :=
  if i < p.high then 8 else if i < p.high+p.mid then 4 else if i < p.recent then 2 else 1

def Profile.coeff (p : Profile) : ℕ → ℕ → ℚ
  | 0, d => if d = 0 then 1 else 0
  | _+1, 0 => 1
  | i+1, d+1 => p.coeff i (d+1) + (d+1:ℚ)*(p.rate i/2048)*p.coeff i d

theorem Profile.evaluate (p : Profile) (i d : ℕ) :
    orderedCost (range i) (fun a => p.rate a/2048) d = p.coeff i d := by
  induction i generalizing d with
  | zero =>
    cases d <;> simp [orderedCost,subsetCost,Profile.coeff]
    right; rw [powersetCard_eq_empty.mpr (by simp),sum_empty]
  | succ i ih =>
    cases d with
    | zero => simp [orderedCost,subsetCost,Profile.coeff]
    | succ d => rw [range_add_one,markerUpdate _ _ (by simp),ih,ih,Profile.coeff]

theorem orderedImage {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) (hf : Function.Injective f) (r : β → ℚ) (d : ℕ) :
    orderedCost (s.image f) r d = orderedCost s (fun i => r (f i)) d := by
  induction s using Finset.induction_on generalizing d with
  | empty => cases d <;> simp [orderedCost,subsetCost]
             left; rw [powersetCard_eq_empty.mpr (by simp),powersetCard_eq_empty.mpr (by simp),sum_empty,sum_empty]
  | @insert a s ha ih =>
    rw [image_insert]
    cases d with
    | zero => simp [orderedCost,subsetCost]
    | succ d =>
      have key : f a ∉ s.image f := by simpa [hf.eq_iff] using ha
      rw [markerUpdate _ _ key,markerUpdate _ _ ha,ih,ih]

theorem Profile.permuted (p : Profile) (e : Equiv.Perm (Fin n)) (d : ℕ) :
    orderedCost univ (fun a => p.rate (e a).val/2048) d = p.coeff n d := by
  let f := fun a => (e a).val
  have eq : univ.image f = range n := by
    ext i
    simp only [mem_image,mem_univ,true_and,mem_range]
    exact ⟨fun ⟨a,h⟩ => h ▸ (e a).isLt,fun h => ⟨e.symm ⟨i,h⟩,by simp [f]⟩⟩
  rw [← p.evaluate,←eq,orderedImage _ f (show Function.Injective f from Fin.val_injective.comp e.injective)]
#print axioms Profile.permuted
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
