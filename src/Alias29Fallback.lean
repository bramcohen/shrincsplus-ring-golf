import Alias29ProfileCode
namespace Short2755.Primary.RootGame.Alias29.Paths
open Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024
def largeBase : ℕ := 2^512
def evalAll (l : List Atom) (B : ℕ) := (l.map (fun e => e.copies * B^e.stay)).sum
def overflow (b s k a c B : ℕ) :=
  (radix b * evalAll (aligned 0) B)^k *
  (radix b * evalAll (cohort s 2 false) B)^a *
  (radix b * evalAll (cohort s 2 true) B)^c
theorem formulas :
    evalAll (aligned 0) largeBase = 15+largeBase ∧
    evalAll (cohort 0 2 false) largeBase = 122+6*largeBase ∧
    evalAll (cohort 1 2 false) largeBase = 60+4*largeBase ∧
    (∀ s < 3, evalAll (cohort s 2 true) largeBase = 104+24*largeBase) ∧
    evalAll (cohort 3 2 true) largeBase = 48+16*largeBase := by decide +kernel

variable {H : Type} [Fintype H] [DecidableEq H] (b : ℕ) (l : H → List Atom)
theorem allRows (B : ℕ) :
    pack B (mult b l) (continuing b l) = ∏ j, radix b * evalAll (l j) B := by
  let f (j : H) (z : TicketAt b l j) :=
    copiesAt b l j z * B^((l j).get z.1).stay
  have t : pack B (mult b l) (continuing b l) = ∏ j, ∑ z, f j z := by
    rw [pack,Fintype.prod_sum f]
    apply sum_congr rfl
    intro s _
    simp only [f,prod_mul_distrib,prod_pow_eq_pow_sum,mult,continuing]
  rw [t]
  apply prod_congr rfl
  intro j _
  rw [Fintype.sum_prod_type]
  simp only [f,copiesAt,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum]
  rw [← List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  let g := fun e : Atom => e.copies * B^e.stay
  change radix b * ((List.finRange (l j).length).map (g ∘ (l j).get)).sum = _
  rw [← List.map_map,List.map_get_finRange]
  rfl

variable (s k a c : ℕ) (e : H ≃ Groups k a c)
local notation "L" => (fun j => profiles s 2 k a c (e j))
theorem loose (B : ℕ) : pack B (mult b L) (continuing b L) = overflow b s k a c B := by
  rw [allRows]
  refine Eq.trans (Fintype.prod_equiv e _ (fun i => radix b * evalAll (profiles s 2 k a c i) B)
    (fun j => rfl)) ?_
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [profiles,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ,Fintype.card_fin,overflow,mul_assoc]

theorem looseAt (hs : s ≤ 4) (ht : k+a+c ≤ 28) (i : ℕ) (hi : i ≤ 28) :
    unpack largeBase (overflow b s k a c largeBase) i =
      atDegree (mult b L) (continuing b L) i := by
  have hsize : Fintype.card H ≤ 28 := by
    rw [Fintype.card_congr e]
    simp only [Groups,Fintype.card_sum,Fintype.card_fin]
    omega
  rw [← loose b s k a c e]
  refine recover _ _ _ 29 ?_ ?_ _ (Nat.lt_succ_of_le hi)
  · intro z
    apply Nat.lt_succ_of_le
    refine le_trans (b:=∑ _ : H, 1) ?_ (by simpa using hsize)
    exact sum_le_sum fun j _ => properProfiles s 2 k a c hs le_rfl (e j) _ (List.get_mem _ _)
  · have t := allRows b L 1
    simp only [pack,one_pow,mul_one,evalAll] at t
    rw [t]
    refine lt_of_le_of_lt (prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun j _ => Nat.mul_le_mul (limits b).2 (safe k a c s 2 hs (Or.inr rfl) (e j)))) ?_
    rw [prod_const,card_univ]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hsize) (by decide +kernel)
#print axioms looseAt
end
end Short2755.Primary.RootGame.Alias29.Paths
