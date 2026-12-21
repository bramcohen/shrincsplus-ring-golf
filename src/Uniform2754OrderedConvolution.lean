import Uniform2754OrderedExtraSlots
namespace Uniform2754.OrderedAssign.Prefix
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000

variable {I : Type} [DecidableEq I] {V : Finset I} {i : I}

variable [Fintype I] {J K F : Type} [Fintype J] [Fintype K] [Fintype F] [DecidableEq F]

theorem cost_at (J : Type) [Fintype J] (W : I → ℚ) (P : Finset F) (V U : Finset I)
    (dis : Disjoint V U) :
    (∑ f ∈ (eligible J F V U).filter (fun f => extra V f=P), ∏ a, W (f a)) =
      coeff W V (Fintype.card J+P.card) * coeff W U (Fintype.card F-P.card) := by
  have leftover : Fintype.card {x // x ∉ P} = Fintype.card F-P.card := by
    rw [Fintype.card_subtype_compl,Fintype.card_coe]
  rw [←leftover,←Fintype.card_coe P,←Fintype.card_sum,←split_cost _ _ _ _ _ dis]
  let e := reorder J P
  refine sum_bij (fun f _ => e.toEmbedding.trans f) (fun f hf =>
    (rearranged J P V U dis f).mp hf) ?_ ?_ ?_
  · intro f _ g _ q
    apply Function.Embedding.ext
    intro a
    obtain ⟨u,rfl⟩ := e.surjective a
    exact congrArg (fun t : ((J ⊕ ↥P) ⊕ {x // x ∉ P}) ↪ I => t u) q
  · intro g hg
    let f := e.symm.toEmbedding.trans g
    have eq : e.toEmbedding.trans f = g := by
      ext u
      exact congrArg g (e.symm_apply_apply u)
    refine ⟨f,(rearranged J P V U dis f).mpr ?_,eq⟩
    rwa [eq]
  intro f _
  exact (Equiv.prod_comp e (fun x => W (f x))).symm

def convolution (U V : ℕ → ℚ) (m f : ℕ) :=
  ∑ i ∈ range (f+1), (f.choose i:ℚ)*U (m+i)*V (f-i)

theorem combine (J F : Type) [Fintype J] [Fintype F] [DecidableEq F]
    (W : I → ℚ) (V U : Finset I) (dis : Disjoint V U) :
    (∑ f ∈ eligible J F V U, ∏ a, W (f a)) =
      convolution (coeff W V) (coeff W U) (Fintype.card J) (Fintype.card F) := by
  rw [←sum_fiberwise_of_maps_to (g:=extra V) (t:=univ) (fun _ _ => mem_univ _)]
  simp_rw [cost_at J W _ V U dis]
  rw [←sum_fiberwise_of_maps_to (g:=Finset.card) (t:=range (Fintype.card F+1))
    (fun s _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ s))),convolution]
  apply sum_congr rfl
  intro i _
  have eq : univ.filter (fun P : Finset F => P.card=i) = (univ : Finset F).powersetCard i := by
    ext P
    simp
  rw [eq]
  have c := fun P (h : P ∈ (univ : Finset F).powersetCard i) => (mem_powersetCard.mp h).2
  calc
    _ = ∑ _P ∈ (univ : Finset F).powersetCard i,
        coeff W V (Fintype.card J+i) * coeff W U (Fintype.card F-i) := by
      exact sum_congr rfl fun P hp => by rw [c P hp]
    _ = _ := by rw [sum_const,card_powersetCard,card_univ,nsmul_eq_mul,mul_assoc]
#print axioms combine
end
end Uniform2754.OrderedAssign.Prefix
