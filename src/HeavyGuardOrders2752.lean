import HeavyGuardWitness2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower
open Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks

variable {L : Type} [Fintype L]

abbrev Charge (L : Type) := (n : Fin 5) → (Fin n.val → ↥shifts) → (Fin n.val → L) → ℚ

def orderCost (p : Charge L) (n : Fin 5) :=
  (∑ d, ∑ g, p n d g) / (n.val.factorial : ℚ)

-- Permutation count as in FirstOrders at af03faba05, with an inner sum over shifts.
theorem weighted (a : L → End) (b : End) (p : Charge L) (x : ℚ)
    (pos : ∀ n d g, 0 ≤ p n d g)
    (pay : ∀ n d g, useful a b g d → x ≤ p n d g) :
    (if Guard a b then x else 0) ≤ ∑ n, orderCost p n := by
  have nn (n : Fin 5) (_ : n ∈ univ) : 0 ≤ orderCost p n :=
    div_nonneg (sum_nonneg fun d _ => sum_nonneg fun g _ => pos n d g) (by positivity)
  split
  · rename_i h
    obtain ⟨S,hs,H⟩ := choose_names a b h
    let n : Fin 5 := ⟨S.card,hs⟩
    let e : Fin n.val ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let listOf (u : Equiv.Perm (Fin n.val)) (i : Fin n.val) := (e (u i)).val
    have inj : Function.Injective listOf := by
      intro u v he
      exact Equiv.ext fun i => e.injective (Subtype.ext (congrFun he i))
    have enum (u : Equiv.Perm (Fin n.val)) : univ.image (listOf u) = S := by
      ext l
      simp only [mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨i,rfl⟩
        exact (e (u i)).property
      intro hl
      obtain ⟨i,hi⟩ := (u.trans e).surjective ⟨l,hl⟩
      exact ⟨i,congrArg Subtype.val hi⟩
    refine le_trans ?_ (single_le_sum nn (mem_univ n))
    unfold orderCost
    rw [le_div_iff₀ (by positivity),sum_comm]
    calc
      _ = ∑ _u : Equiv.Perm (Fin n.val), x := by
        rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ u, ∑ d, p n d (listOf u) := by
        refine sum_le_sum fun u _ => ?_
        obtain ⟨d,hd⟩ := H (listOf u)
          (fun _ _ he => u.injective (e.injective (Subtype.ext he))) (enum u)
        exact (pay n d _ hd).trans (single_le_sum (fun d _ => pos n d _) (mem_univ d))
      _ = ∑ g ∈ univ.image listOf, ∑ d, p n d g := (sum_image inj.injOn).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ =>
        sum_nonneg fun d _ => pos n d g
  · exact sum_nonneg nn

#print axioms weighted
end GuardPower
end
end Uniform2752.Heavy.Middle
