import Uniform2754HighSourceInitial
import Uniform2754HighSourceTail
import Uniform2754HighSourcePoint

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {n : ℕ}
def liveSet (s : Finset (Fin n)) (P : Fin n → Ticket → Prop) (a : Bucket n) :=
  s.filter (fun i => P i (a i))

theorem prescribed (s t : Finset (Fin n)) (h : t ⊆ s) (P : Fin n → Ticket → Prop) :
    avg (fun a : Bucket n => Masks.ind (t ⊆ liveSet s P a)) =
      ∏ i ∈ t, avg (fun x => Masks.ind (P i x)) := by
  let f := fun i x => if i∈t then Masks.ind (P i x) else 1
  have eq (a : Bucket n) : Masks.ind (t ⊆ liveSet s P a) = ∏ i, f i (a i) := by
    by_cases u : t ⊆ liveSet s P a
    · rw [show Masks.ind (t ⊆ liveSet s P a)=1 from if_pos u]
      symm
      apply prod_eq_one
      intro i _
      by_cases m : i∈t
      · simp [f,m,Masks.ind,(mem_filter.mp (u m)).2]
      simp [f,m]
    obtain ⟨i,m,v⟩ := not_subset.mp u
    have b : ¬ P i (a i) := fun p => v (mem_filter.mpr ⟨h m,p⟩)
    rw [show Masks.ind (t ⊆ liveSet s P a)=0 from if_neg u]
    exact (prod_eq_zero (mem_univ i) (by simp [f,m,Masks.ind,b])).symm
  simp only [eq,independent]
  rw [←prod_subset (subset_univ t) (f:=fun i => avg (f i)) (by
    intro i _ hi
    simp only [f,if_neg hi,avgConst])]
  apply prod_congr rfl
  intro i hi
  simp only [f,if_pos hi]

theorem ticketTail (s : Finset (Fin n)) (P : Fin n → Ticket → Prop) (r : Fin n → ℚ)
    (hr : ∀ i, 0≤r i) (d late : ℕ) (E : ℚ) (mass : ∑ i ∈ s, r i ≤ 16*(2*E+late/2048))
    (hit : ∀ i ∈ s, avg (fun x => Masks.ind (P i x)) ≤ r i) :
    avg (fun a : Bucket n => Masks.ind (d≤(liveSet s P a).card)) ≤
      min 1 ((16*(2*E+late/2048))^d / d.factorial) := by
  let w := fun _ : Bucket n => (1:ℚ)/Fintype.card (Bucket n)
  have eq (A : Bucket n → Prop) :
      avg (fun a => Masks.ind (A a)) = eventMass w A := by
    simp only [avg,Masks.ind,sum_div,eventMass,w,ite_div,zero_div]
  have unit : ∑ x, w x = 1 := avgConst (A:=Bucket n) 1 |>.symm.symm |>
    (fun h => by simpa only [avg,sum_div,w] using h)
  rw [eq]
  refine activationTail w (fun _ => by unfold w; positivity) unit s (liveSet s P)
    (fun _ => filter_subset ..) r hr d late E mass ?_
  intro t ht
  have h := (mem_powersetCard.mp ht).1
  rw [←eq,prescribed s t h]
  apply prod_le_prod
  · intro i _
    unfold avg
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro x _
    unfold Masks.ind
    split <;> norm_num
  intro i hi
  exact hit i (h hi)
#print axioms ticketTail
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
