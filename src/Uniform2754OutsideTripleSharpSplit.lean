import Uniform2754OutsideTripleSharpWords
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
open Finset
noncomputable section
set_option maxHeartbeats 2000000

/-- r includes all releases. Only the w wide releases can return at the earlier lag. -/
def splitFee (q d w r : ℕ) : ℚ :=
  ((q:ℚ)^(4*d)*headFee q (4*d))^4 * tailFee q (4*w)^3 * tailFee q (4*r)

theorem splitPos (q d w r : ℕ) : 0 ≤ splitFee q d w r := by
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (Gpos ..).le _)) (Gpos ..).le

theorem collectSplit {q : ℕ} (hq : 0 < q) {I : Type} [DecidableEq I] (S : Finset I)
    (d w r : I → ℕ) :
    (∏ i ∈ S,splitFee q (d i) (w i) (r i)) ≤
      splitFee q (∑ i ∈ S,d i) (∑ i ∈ S,w i) (∑ i ∈ S,r i) := by
  simp only [splitFee,headFee,tailFee,prod_mul_distrib,prod_pow,prod_pow_eq_pow_sum,mul_sum]
  have A := collectF S (fun i => 4*d i) q 1
  have B := collectG S (fun i => 4*w i) (by decide : 0 < 1) hq
  have C := collectG S (fun i => 4*r i) (by decide : 0 < 1) hq
  have nn (f : I → ℕ) : 0 ≤ ∏ i ∈ S,G (rate q 1) (4*f i) :=
    prod_nonneg (fun _ _ => (Gpos ..).le)
  have z := pow_le_pow_left₀ (prod_nonneg (fun _ _ => (Fpos ..).le)) A 4
  refine mul_le_mul ?_ C (nn r) (mul_nonneg (by positivity) (pow_nonneg (Gpos ..).le _))
  refine mul_le_mul ?_ (pow_le_pow_left₀ (nn w) B 3) (pow_nonneg (nn w) _) (by positivity)
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left z (by positivity)

theorem splitSchedule {I : Type} [Fintype I] {q : ℕ} (hq : 0 < q)
    (d w r : I → ℕ) (s t : Equiv.Perm I) (p : I → ℚ)
    (pos : ∀ i, 0 ≤ p i)
    (budget : ∀ i, p i ≤ ((q:ℚ)+3*w (s i)+r (t i))^d i) :
    (∏ i,p i)^16 ≤ ∏ i,splitFee q (d i) (w i) (r i) := by
  have h (i) : p i ^ 16 ≤ ((q:ℚ)+3*w (s i)+r (t i))^(16*d i) := by
    rw [mul_comm (16:ℕ),pow_mul]
    exact pow_le_pow_left₀ (pos i) (budget i) 16
  have upper (i) := (h i).trans (sharpSlot hq (d i) (w (s i)) (r (t i)))
  rw [←prod_pow]
  apply (prod_le_prod (s:=univ) (fun i _ => pow_nonneg (pos i) 16)
    (fun i _ => upper i)).trans_eq
  simp only [splitFee,prod_mul_distrib,prod_pow]
  rw [Equiv.prod_comp s (fun i => tailFee q (4*w i)),
    Equiv.prod_comp t (fun i => tailFee q (4*r i))]

theorem splitWords {q : ℕ} (hq : 0 < q)
    (d w r : Slots → ℕ) (s t : Equiv.Perm Slots) (p : Slots → ℚ)
    (pos : ∀ i, 0 ≤ p i)
    (budget : ∀ i, p i ≤ ((q:ℚ)+3*w (s i)+r (t i))^d i) :
    (∏ i,p i)^16 ≤
      ∏ b : Fin 11,splitFee q (∑ j,d (b,j)) (∑ j,w (b,j)) (∑ j,r (b,j)) := by
  apply (splitSchedule hq d w r s t p pos budget).trans
  rw [Fintype.prod_prod_type]
  exact prod_le_prod (fun i _ => prod_nonneg fun j _ => splitPos ..)
    (fun b _ => collectSplit hq univ (fun j => d (b,j)) (fun j => w (b,j)) (fun j => r (b,j)))

#print axioms splitWords
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
