import Alias29Synthetic
namespace Short2755.Primary.RootGame.Alias29.Paths
open Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
set_option exponentiation.threshold 3000
variable {H : Type} [Fintype H] [DecidableEq H] (b : ℕ) (l : H → List Atom)
abbrev Assignment := (j : H) → TicketAt b l j
def copiesAt (j : H) (a : TicketAt b l j) := ((l j).get a.1).copies
def mult (s : Assignment b l) := ∏ j, copiesAt b l j (s j)
def continuing (s : Assignment b l) := ∑ j, ((l j).get (s j).1).stay
def units (s : Assignment b l) (i : Fin 12) :=
  bin (radix b) (population b l s) i * mult b l s
theorem packedSynthetic :
    gridValue b (multi b) (fun t => ∏ j, evalList b (base^12) t (l j)) =
      (pack (base^12) (fun s => zipRow base (units b l s)) (continuing b l) : ℤ) := by
  apply Int.cast_injective (α:=ℚ)
  rw [← synthetic,Int.cast_natCast,billAt,pack,Nat.cast_sum]
  apply sum_congr rfl
  intro s _
  have q : zipRow base (units b l s) = multi b (population b l s) * mult b l s := by
    rw [zipRow,multi,_root_.Alias29.CDF.acc_eq,← Fin.sum_univ_eq_sum_range,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    unfold units
    ring
  rw [q]
  simp only [chargeAt,← Nat.cast_prod,prod_mul_distrib,prod_pow_eq_pow_sum,continuing,
    Nat.cast_mul,mult,copiesAt,mul_assoc]

theorem spaceSynthetic (ht : Fintype.card H ≤ 6) (hl : ∀ j, sumCopies (l j) ≤ 128) :
    (∑ s, ∑ i, units b l s i) < base := by
  have mx (j : H) : (∑ z, copiesAt b l j z) ≤ 262144 := by
    rw [Fintype.sum_prod_type]
    have q : sumCopies (l j) = ∑ i : Fin (l j).length, ((l j).get i).copies := by
      rw [← List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
      change _ = ((List.finRange (l j).length).map (Atom.copies ∘ (l j).get)).sum
      rw [← List.map_map,List.map_get_finRange]
      rfl
    simp only [copiesAt,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum,← q]
    exact Nat.mul_le_mul (limits b).2 (hl j)
  have mass : (∑ s, mult b l s) ≤ 262144^6 := by
    rw [show (∑ s, mult b l s) = ∏ j, ∑ z, copiesAt b l j z from
      (Fintype.prod_sum (copiesAt b l)).symm]
    refine (prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => mx j)).trans ?_
    rw [prod_const,card_univ]
    exact Nat.pow_le_pow_right (by decide) ht
  have lim (s : Assignment b l) (i : Fin 12) : bin (radix b) (population b l s) i ≤ 8388608 := by
    have g : population b l s ≤ 2048 := by
      unfold population Contacts.admitted
      refine (card_le_univ _).trans ?_
      rw [Fintype.card_fin]
      exact (limits b).2
    unfold bin
    split
    · exact (Nat.sub_le _ _).trans (by omega)
    · exact (min_le_left _ _).trans ((Nat.sub_le _ _).trans (by omega))
  calc
    _ ≤ ∑ s, ∑ _ : Fin 12, 8388608 * mult b l s :=
      sum_le_sum (fun s _ => sum_le_sum fun i _ => Nat.mul_le_mul_right _ (lim s i))
    _ = 12 * (8388608 * ∑ s, mult b l s) := by
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_sum]
    _ ≤ 12 * (8388608 * 262144^6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ mass)
    _ < base := by decide +kernel
#print axioms packedSynthetic
#print axioms spaceSynthetic
end
end Short2755.Primary.RootGame.Alias29.Paths
