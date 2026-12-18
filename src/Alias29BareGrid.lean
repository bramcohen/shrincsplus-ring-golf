import Alias29SelectionSupport
import Alias29IntegerPad
namespace Short2755.Primary.RootGame.Alias29.Paths
open Finset _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H] (l : H → List Atom)
abbrev Bare := (j : H) → Fin (l j).length
def bareWeight (x : Bare l) := ∏ j, ((l j).get (x j)).copies
def bareStay (x : Bare l) := ∑ j, ((l j).get (x j)).stay
theorem barePack (B : ℕ) :
    pack B (bareWeight l) (bareStay l) = ∏ j, evalAll (l j) B := by
  let g := fun e : Atom => e.copies * B^e.stay
  let f (j : H) (z : Fin (l j).length) := g ((l j).get z)
  have t : pack B (bareWeight l) (bareStay l) = ∏ j, ∑ z, f j z := by
    rw [pack,Fintype.prod_sum f]
    apply sum_congr rfl
    intro x _
    simp only [f,g,prod_mul_distrib,prod_pow_eq_pow_sum,bareWeight,bareStay]
  rw [t]
  apply prod_congr rfl
  intro j _
  rw [← List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  change ((List.finRange (l j).length).map (g ∘ (l j).get)).sum = _
  rw [←List.map_map,List.map_get_finRange]
  rfl
variable (b s k a c : ℕ)
local notation "P" => profiles s 2 k a c
def rawFull (s k a c B : ℕ) :=
    (evalAll (aligned 0) B)^k * (evalAll (cohort s 2 false) B)^a * (evalAll (cohort s 2 true) B)^c
theorem bareFull (B : ℕ) :
    pack B (bareWeight P) (bareStay P) = rawFull s k a c B := by
  rw [barePack,Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [profiles,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ,Fintype.card_fin,rawFull,mul_assoc]
theorem largeFull (B : ℕ) :
    overflow b s k a c B = radix b^(k+a+c) * rawFull s k a c B := by
  simp only [overflow,rawFull,mul_pow,pow_add]
  ring
theorem smallFull (hs : s ≤ 4) :
    rawFull s k a c (2^256) = Integer.full s k a c := by
  unfold Integer.full rawFull
  have r : evalAll (aligned 0) (2^256) = 15+2^256 := by decide +kernel
  have e : evalAll (cohort s 2 false) (2^256) =
      (if s=0 then (122+6*2^256) else if s=1 then 60+4*2^256 else 0) := by
    interval_cases s <;> decide +kernel
  have z : evalAll (cohort s 2 true) (2^256) =
      (if s<3 then 104+24*2^256 else if s=3 then 48+16*2^256 else 0) := by
    interval_cases s <;> decide +kernel
  rw [r,e,z]
theorem bareBound (hs : s ≤ 4) (ht : k+a+c ≤ 28) :
    ∑ x, bareWeight P x ≤ 128^28 := by
  have h := barePack P 1
  simp only [pack,one_pow,mul_one,evalAll] at h
  rw [h]
  refine le_trans (prod_le_prod (fun _ _ => Nat.zero_le _)
    (fun j _ => safe k a c s 2 hs (Or.inr rfl) j)) ?_
  rw [prod_const,card_univ]
  apply Nat.pow_le_pow_right (by decide)
  simp [Groups];omega
#print axioms bareBound
end
end Short2755.Primary.RootGame.Alias29.Paths
