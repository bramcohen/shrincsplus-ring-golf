import Uniform2754HighSourceOrbitRankClass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 17500
variable {X Y : Type} [Fintype X] [Fintype Y] (P : RankLaw X) (Q : RankLaw Y)
    {k n : ℕ}
abbrev Population (X Y : Type) (k n : ℕ) := (Fin k → X) × (Fin n → Y)
def misses (b : Population X Y k n) := P.laneMiss b.1 ∩ Q.laneMiss b.2
def byPair (r s : ℕ) (b : Population X Y k n) :=
   (P.laneMass b.1*Masks.ind ((P.laneSurvives b.1).card=r))*
   (Q.laneMass b.2*Masks.ind ((Q.laneSurvives b.2).card=s))
def pairPrice (k n r s : ℕ) (A : WordMask) := P.counts k r A * Q.counts n s A

theorem pairLaw (k n r s : ℕ) (M : WordMask) :
    difference (P.pairPrice Q k n r s) M =
    ∑ b : Population X Y k n,P.byPair Q r s b*Masks.ind (P.misses Q b=M) := by
  rw [←recoverMiss]
  apply congrArg (fun f => difference f M)
  funext A
  rw [pairPrice,P.countEq,Q.countEq,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  have test : Masks.ind (A ⊆ P.laneMiss x ∩ Q.laneMiss y) =
      Masks.ind (A ⊆ P.laneMiss x)*Masks.ind (A ⊆ Q.laneMiss y) := by
    by_cases p : A ⊆ P.laneMiss x <;> by_cases q : A ⊆ Q.laneMiss y <;>
      simp [Masks.ind,subset_inter_iff,p,q]
  dsimp only [byPair,misses]
  rw [test]
  ring

def rankCoeff (k n h : ℕ) (M : WordMask) :=
  (∑ r ∈ range (k+1),∑ s ∈ range (n+1),
    if r+s=h then difference (P.pairPrice Q k n r s) M else 0) / n.factorial

def gained (b : Population X Y k n) :=
    (P.laneSurvives b.1).card+(Q.laneSurvives b.2).card

def rankReceipt (h : ℕ) (M : WordMask) (b : Population X Y k n) :=
    P.laneMass b.1*Q.laneMass b.2*Masks.ind (P.gained Q b=h)*Masks.ind (P.misses Q b=M)

theorem sumPair (h : ℕ) (M : WordMask) (b : Population X Y k n) :
    (∑ r ∈ range (k+1),∑ s ∈ range (n+1),
       if r+s=h then P.byPair Q r s b*Masks.ind (P.misses Q b=M) else 0) =
    P.rankReceipt Q h M b := by
  have first : (P.laneSurvives b.1).card∈range (k+1) := by
    simpa using Nat.lt_succ_of_le (card_le_univ (P.laneSurvives b.1))
  have second : (Q.laneSurvives b.2).card∈range (n+1) := by
    simpa using Nat.lt_succ_of_le (card_le_univ (Q.laneSurvives b.2))
  rw [sum_eq_single_of_mem _ first]
  · rw [sum_eq_single_of_mem _ second]
    · simp only [byPair,rankReceipt,gained,Masks.ind,if_true,mul_one]
      by_cases e : (P.laneSurvives b.1).card+(Q.laneSurvives b.2).card=h <;> simp [e]
    intro j _ hj
    simp [byPair,Masks.ind,Ne.symm hj]
  intro j _ hj
  simp [byPair,Masks.ind,Ne.symm hj]
#print axioms pairLaw
#print axioms sumPair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
