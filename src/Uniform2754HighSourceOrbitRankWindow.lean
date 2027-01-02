import Uniform2754HighSourceOrbitRankClass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 17500
section
section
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

variable {X Y : Type} [Fintype X] [Fintype Y] (P : RankLaw X) (Q : RankLaw Y)
    (k n h : ℕ) (M : WordMask)

theorem exactRank :
    P.rankCoeff Q k n h M =
    (∑ b : Population X Y k n,P.rankReceipt Q h M b)/n.factorial := by
  let F := fun (r s : ℕ) (b : Population X Y k n) =>
    if r+s=h then P.byPair Q r s b*Masks.ind (P.misses Q b=M) else 0
  have eq (r s : ℕ) : (if r+s=h then difference (P.pairPrice Q k n r s) M else 0) =
      ∑ b,F r s b := by
    by_cases e : r+s=h <;> simp only [F,e,if_true,if_false,sum_const_zero,pairLaw]
  unfold rankCoeff
  simp_rw [eq]
  have ex (r : ℕ) : (∑ s ∈ range (n+1),∑ b,F r s b) =
      ∑ b,∑ s ∈ range (n+1),F r s b := sum_comm
  simp_rw [ex]
  rw [sum_comm]
  exact congrArg (· / (n.factorial:ℚ)) (sum_congr rfl (fun b _ => sumPair P Q h M b))

theorem nonnegative : 0 ≤ P.rankCoeff Q k n h M := by
  rw [exactRank]
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro b _
  exact mul_nonneg (mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => P.ok _)
    (prod_nonneg fun _ _ => Q.ok _)) (indPos _)) (indPos _)
#print axioms exactRank
#print axioms nonnegative
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

def merge (P : RankLaw X) (Q : RankLaw Y) : RankLaw (X ⊕ Y) where
  mass := Sum.elim P.mass Q.mass
  ok := by rintro (x|y); exact P.ok x; exact Q.ok y
  miss := Sum.elim P.miss Q.miss
  live := Sum.elim P.live Q.live

theorem mergeRate (P : RankLaw X) (Q : RankLaw Y) (A : WordMask) (v : Bool) :
    (P.merge Q).rate A v = P.rate A v + Q.rate A v := by
  rw [rate,Fintype.sum_sum_type]
  rfl

def mix (g : I → ℚ) (p : ∀ i,0 ≤ g i) (P : I → RankLaw X) : RankLaw (I × X) where
  mass := fun x => g x.1 * (P x.1).mass x.2
  ok := fun x => mul_nonneg (p _) ((P _).ok _)
  miss := fun x => (P x.1).miss x.2
  live := fun x => (P x.1).live x.2

theorem mixRate (g : I → ℚ) (p : ∀ i,0 ≤ g i) (P : I → RankLaw X)
    (A : WordMask) (v : Bool) :
    (mix g p P).rate A v = ∑ i,g i*(P i).rate A v := by
  rw [rate,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [rate,mul_sum]
  exact sum_congr rfl (fun x _ => mul_assoc _ _ _)
#print axioms mixRate
#print axioms mergeRate
end

variable {X : Type} [Fintype X]
structure Digits (X : Type) [Fintype X] where
  wt : X → ℚ
  ok : ∀ x,0 ≤ wt x
  norm : ∑ x, wt x = 1
  send : X → Fin 4 → Prop

namespace Digits
variable (D : Digits X)
def quiet (a b : ℕ) (A : WordMask) (x : X) :=
   ∀ i∈A,a ≤ i.val → i.val < b → ¬D.send x i
def test (a b : ℕ) (A : WordMask) := ∑ x,D.wt x*Masks.ind (D.quiet a b A x)
def segment (a b : ℕ) (V : WordMask) (live : Bool) : RankLaw X where
  mass := D.wt
  ok := D.ok
  miss := fun x => univ.filter (fun i => i∉V ∧ (a ≤ i.val → i.val < b → ¬D.send x i))
  live := fun _ => live

theorem window (a b : ℕ) (V A : WordMask) (w v : Bool) :
    (D.segment a b V w).rate A v =
      if v=w ∧ Disjoint A V then D.test a b A else 0 := by
  have law (x : X) : (v=true ↔ (D.segment a b V w).live x=true) ∧
      A⊆(D.segment a b V w).miss x ↔ (v=w ∧ Disjoint A V) ∧ D.quiet a b A x := by
    have same : (v=true ↔ (D.segment a b V w).live x=true) ↔ v=w := by
      cases v <;> cases w <;> simp [segment]
    rw [same,disjoint_left]
    constructor
    · rintro ⟨e,h⟩
      exact ⟨⟨e,fun _ hi => (mem_filter.mp (h hi)).2.1⟩,
        fun _ hi => (mem_filter.mp (h hi)).2.2⟩
    rintro ⟨⟨e,h⟩,q⟩
    exact ⟨e,fun _ hi => mem_filter.mpr ⟨mem_univ _,h hi,q _ hi⟩⟩
  simp only [rate,law]
  by_cases e : v=w ∧ Disjoint A V <;> simp [segment,test,Masks.ind,e]

theorem emptyTest (a : ℕ) (A : WordMask) : D.test a a A = 1 := by
  have e (x : X) : D.quiet a a A x := fun _ _ h k => False.elim ((not_lt_of_ge h) k)
  simpa [test,Masks.ind,e] using D.norm
#print axioms window
#print axioms emptyTest
end Digits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
