import Uniform2754OutsideTripleSharp
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
open Finset
noncomputable section
set_option maxHeartbeats 1800000

theorem sharpPos (q d r : ℕ) : 0 ≤ sharpFee q d r := by
  exact mul_nonneg (mul_nonneg (by positivity) (Fpos ..).le) (Gpos ..).le

theorem collectSharp {q : ℕ} (hq : 0 < q) {I : Type} [DecidableEq I] (S : Finset I)
    (d r : I → ℕ) :
    (∏ i ∈ S,sharpFee q (d i) (r i)) ≤ sharpFee q (∑ i ∈ S,d i) (∑ i ∈ S,r i) := by
  simp only [sharpFee,headFee,tailFee,prod_mul_distrib,prod_pow_eq_pow_sum,mul_sum]
  have A := collectF S (fun i => 4*d i) q 1
  have B := collectG S (fun i => 4*r i) (by decide : 0 < 1) hq
  exact mul_le_mul (mul_le_mul_of_nonneg_left A (by positivity)) B
    (prod_nonneg (fun _ _ => (Gpos ..).le)) (mul_nonneg (by positivity) (Fpos ..).le)

theorem sharpSchedule {I : Type} [Fintype I] {q : ℕ} (hq : 0 < q)
    (d r : I → ℕ) (s t : Equiv.Perm I) (p : I → ℚ)
    (pos : ∀ i, 0 ≤ p i)
    (budget : ∀ i, p i ≤ ((q:ℚ)+3*r (s i)+r (t i))^d i) :
    (∏ i,p i)^4 ≤ ∏ i,sharpFee q (d i) (r i) := by
  have h (i) := pow_le_pow_left₀ (pos i) (budget i) 16
  have u (i) : p i ^ 16 ≤ ((q:ℚ)+3*r (s i)+r (t i))^(16*d i) := by rw [mul_comm (16:ℕ),pow_mul]; exact h i
  have upper (i) := (u i).trans (sharpSlot hq (d i) (r (s i)) (r (t i)))
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (prod_nonneg (fun _ _ => sharpPos ..))
  rw [←pow_mul,←prod_pow]
  apply (prod_le_prod (s:=univ) (fun i _ => by exact pow_nonneg (pos i) 16)
    (fun i _ => upper i)).trans_eq
  simp only [sharpFee,prod_mul_distrib,prod_pow]
  rw [Equiv.prod_comp s (fun i => tailFee q (4*r i)),
    Equiv.prod_comp t (fun i => tailFee q (4*r i))]
  ring

abbrev Slots := Fin 11 × Fin 4

theorem sharpWords {q : ℕ} (hq : 0 < q)
    (d r : Slots → ℕ) (s t : Equiv.Perm Slots)
    (w : ∀ i, Fin (d i) → Fin q → ℚ)
    (S : ∀ i, Finset (Fin (d i) → Fin q))
    (pos : ∀ i a h, 0 ≤ w i a h)
    (rows : ∀ i a, (∑ h,w i a h) ≤ (q:ℚ)+3*r (s i)+r (t i)) :
    (∏ i, ∑ f ∈ S i, ∏ a,w i a (f a))^4 ≤
      ∏ b : Fin 11,sharpFee q (∑ j,d (b,j)) (∑ j,r (b,j)) := by
  apply (sharpSchedule hq d r s t _ (fun i =>
    sum_nonneg (fun f _ => prod_nonneg (fun a _ => pos i a (f a))))
    (fun i => Historical.offer _ _ (w i) (S i) (pos i) (rows i))).trans
  rw [Fintype.prod_prod_type]
  exact prod_le_prod (fun i _ => prod_nonneg fun j _ => sharpPos ..)
    (fun b _ => collectSharp hq univ (fun j => d (b,j)) (fun j => r (b,j)))

#print axioms sharpWords
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
