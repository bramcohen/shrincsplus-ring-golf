import Uniform2754ChainOrderedProofCost
import Uniform2754ChainOrderedProofWitness
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)


theorem activeUnion {Ω : Type} [Fintype Ω] (A B : Finset (Fin n)) (sep : Disjoint A B)
    (r : Fin n → ℚ) (m f : ℕ) (p : ℚ) (E : Ω → Prop)
    (φ : Finset (Fin n) → Equiv.Perm (Fin m) → Ω → Prop)
    (cover : ∀ X, E X → ∃ L ∈ A.powersetCard m, ∃ σ, φ L σ X)
    (each : ∀ L ∈ A.powersetCard m, ∀ σ, probability (φ L σ) ≤
      p * (∏ a ∈ L, r a) * orderedCost ((A \ L) ∪ B) r f) :
    probability E ≤ p * activeCost A B r m f := by
  rw [←pricedOrder A B sep,mul_sum,mul_sum]
  refine bucketUnion E _ (fun L X => ∃ σ, φ L σ X) _ cover ?_
  intro L hL
  have bound := bucketUnion (fun X => ∃ σ, φ L σ X) univ (φ L)
    (fun _ => p * (∏ a ∈ L, r a) * orderedCost ((A \ L) ∪ B) r f)
    (fun _ h => by obtain ⟨σ,t⟩ := h;exact ⟨σ,mem_univ _,t⟩) (fun σ _ => each L hL σ)
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at bound
  exact bound.trans_eq (by ring)

theorem singleMenu (A B : Finset (Fin n)) (sep : Disjoint A B)
    (r : Fin n → ℚ) (nn : ∀ a, 0 ≤ r a) (d : ℚ) (dn : 0 ≤ d)
    (fee : ∀ a ∈ A, v.unit a ≤ r a * d) (ha : owners xs ⊆ A)
    (c : Clock xs) (S : Finset (Fin n)) (sub : S ⊆ owners xs) (D : Fin n → ℕ)
    (hh : h ≤ 11) (last : j+h ≤ 45) (short : xs.length ≤ 10)
    (hb : Reentry.Uniform2754.HighSource.history v.H b) (e : realization k x j h b xs)
    (f : ℕ) (E : Bucket n → Prop) (φ : Finset (Fin n) → Bucket n → Prop)
    (cover : ∀ X, E X → ∃ F ∈ ((A \ owners xs) ∪ B).powersetCard f, φ F X)
    (each : ∀ F ∈ ((A \ owners xs) ∪ B).powersetCard f,
      Appointments v c S F D r (S.card+f) (φ F)) :
    probability E ≤
      (probability (Reentry.Uniform2754.HighSource.history v.H) * d^xs.length *
       (S.card+f).descFactorial S.card * (∏ a ∈ S, recent c D a)) *
      (∏ a ∈ owners xs,r a) * orderedCost ((A \ owners xs) ∪ B) r f := by
  have dis : Disjoint S ((A \ owners xs) ∪ B) := by
    refine disjoint_left.mpr fun a u w => ?_
    rcases mem_union.mp w with y|y
    · exact (mem_sdiff.mp y).2 (sub u)
    · exact disjoint_left.mp sep (ha (sub u)) y
  have usd := orderFresh v c S _ D r (fun a _ => nn a) dis hh last hb e f E φ cover each
  have count := (mem_powersetCard.mp (menuCode e hh (.inr (by omega))).2.1).2
  have sf : Reentry.Uniform2754.HighSource.sizeFactor xs.length=1 := by
    unfold Reentry.Uniform2754.HighSource.sizeFactor
    rw [if_neg (by omega)]
  rw [sf,mul_one] at usd
  have changeP := prod_le_prod (s:=owners xs) (f:=v.unit) (g:=fun a => r a * d)
    (fun a _ => by
      unfold Population.unit Population.base datedRate
      have g : 1 ≤ degreeScale k.val (j+1) := le_max_left ..
      have : 0 ≤ degreeScale k.val (j+1) := by linarith
      split_ifs <;> positivity)
    (fun a z => fee a (ha z))
  rw [prod_mul_distrib,prod_const,count] at changeP
  have pr := probNN (Reentry.Uniform2754.HighSource.history v.H)
  have fresh : 0 ≤ orderedCost ((A \ owners xs) ∪ B) r f := by
    unfold orderedCost subsetCost
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => prod_nonneg fun a _ => nn a)
  have old : 0 ≤ ∏ a ∈ S, recent c D a := prod_nonneg fun _ _ => by unfold recent;positivity
  refine usd.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left changeP pr) (by positivity))
    old) fresh).trans_eq ?_)
  ring
#print axioms singleMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
