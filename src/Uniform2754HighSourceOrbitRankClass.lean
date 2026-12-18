import Uniform2754HighSourceOrbitRankProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 17000

structure RankLaw (X : Type) where
  mass : X → ℚ
  ok : ∀ x,0 ≤ mass x
  miss : X → WordMask
  live : X → Bool

namespace RankLaw
variable {X : Type} [Fintype X] (P : RankLaw X) {n : ℕ}

def rate (A : WordMask) (v : Bool) :=
  ∑ x,P.mass x*Masks.ind ((v=true ↔ P.live x=true) ∧ A⊆P.miss x)

def counts (n r : ℕ) (A : WordMask) :=
    (n.choose r:ℚ)*(P.rate A false)^(n-r)*(P.rate A true)^r

theorem factorOne (S : Finset (Fin n)) (A : WordMask) :
    factors (fun _ => P.mass) (fun _ => P.miss) (fun _ => P.live) S A =
      (P.rate A false)^(n-S.card)*(P.rate A true)^S.card := by
  unfold factors
  rw [←prod_sdiff (subset_univ S)]
  have on (i : Fin n) (h : i∈S) : (∑ x,roleFactor (fun _ => P.mass) (fun _ => P.miss)
      (fun _ => P.live) S A i x)=P.rate A true := by simp [roleFactor,rate,h]
  have off (i : Fin n) (h : i∈univ \ S) : (∑ x,roleFactor (fun _ => P.mass) (fun _ => P.miss)
      (fun _ => P.live) S A i x)=P.rate A false := by simp [roleFactor,rate,(mem_sdiff.mp h).2]
  rw [prod_congr rfl off,prod_congr rfl on,prod_const,prod_const,
    card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin]

def laneMass (b : Fin n → X) := ∏ i,P.mass (b i)
def laneSurvives (b : Fin n → X) := remains (fun _ => P.live) b
def laneMiss (b : Fin n → X) := uncovered (fun _ => P.miss) b

theorem countEq (n r : ℕ) (A : WordMask) :
    P.counts n r A =
    ∑ b : Fin n → X,(P.laneMass b * Masks.ind ((P.laneSurvives b).card=r))*
      Masks.ind (A⊆P.laneMiss b) := by
  let U := (univ : Finset (Fin n)).powersetCard r
  have eq : P.counts n r A = ∑ S ∈ U,
      factors (fun _ => P.mass) (fun _ => P.miss) (fun _ => P.live) S A := by
    rw [sum_congr rfl (show ∀ S ∈ U,factors (fun _ => P.mass) (fun _ => P.miss) (fun _ => P.live) S A =
        (P.rate A false)^(n-r)*(P.rate A true)^r from fun S h => by
          rw [P.factorOne,(mem_powersetCard.mp h).2])]
    unfold U counts
    rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin,mul_assoc]
  rw [eq]
  simp only [factors,Fintype.prod_sum,rollProduct]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  have iff : P.laneSurvives b∈U ↔ (P.laneSurvives b).card=r := by
    simp [U]
  have one : (∑ S ∈ U,Masks.ind (P.laneSurvives b=S)) =
      Masks.ind ((P.laneSurvives b).card=r) := by
    by_cases e : P.laneSurvives b ∈ U
    · rw [sum_eq_single_of_mem _ e]
      · simp [Masks.ind,iff.mp e]
      intro i _ z
      simp [Masks.ind,Ne.symm z]
    rw [sum_eq_zero (fun i hi => by
      have g : P.laneSurvives b ≠ i := by rintro rfl;exact e hi
      simp [Masks.ind,g])]
    simp [Masks.ind,mt iff.mpr e]
  unfold laneSurvives at *
  unfold laneMiss laneMass
  rw [←sum_mul,←mul_sum]
  rw [one]
#print axioms countEq
end RankLaw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
