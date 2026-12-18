import Uniform2754OutsideTripleLoadBandLocal
import Uniform2754OutsideTripleRepairAlias
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- Width bias, two release ages and arbitrary positive surcharges.
The sets count the still eligible labels in each group. -/
structure Ages (n : ℕ) where
  eligible : Finset (Fin n)
  wide : Finset (Fin n)
  narrow : Finset (Fin n)
  extra : Fin n → ℚ
  bias : ℚ
  nonnegative : ∀ i, 0 ≤ extra i
  pos : 0 ≤ bias

def Ages.units (a : Ages n) (i : Fin n) : ℚ :=
  (if i ∈ a.eligible then a.bias else 0) + (if i ∈ a.wide then 3 else 0) +
  (if i ∈ a.narrow then 1 else 0) + a.extra i

def Ages.price (a : Ages n) (i : Fin n) := a.units i * (2050/2048) / 2048

def Ages.surcharge (a : Ages n) : ℚ :=
  3 * a.wide.card + a.narrow.card + ∑ i,a.extra i

theorem Ages.sum (a : Ages n) : ∑ i,a.price i =
    (a.bias*a.eligible.card+a.surcharge)*(2050/2048)/2048 := by
  unfold price units surcharge
  rw [←sum_div,←sum_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib]
  rw [←sum_filter,←sum_filter,←sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  ring

def Ages.fits (a : Ages n) (Q : ℕ) :=
  (a.bias*a.eligible.card + a.surcharge)*(2050/2048) ≤ Q

theorem Ages.affords {e : Token} {Q : ℕ} (a : Ages n) (cap : a.fits Q)
    (rate : ∀ i, Local k t r W i e (a.price i)) :
    affordableQ Q k t r W e := by
  refine ⟨a.price,?_,?_,rate⟩
  · intro i
    have hb := a.pos
    have h := a.nonnegative i
    unfold price units
    split_ifs <;> positivity
  rw [a.sum]
  exact div_le_div_of_nonneg_right cap (by norm_num)

theorem Ages.cap25 (a : Ages n) (low : a.eligible.card ≤ 19)
    (width : a.bias ≤ 16/15) (excess : a.surcharge ≤ 4) : a.fits 25 := by
  have b : (a.eligible.card:ℚ) ≤ 19 := by exact_mod_cast low
  unfold fits
  push_cast
  linarith only [mul_le_mul width b (Nat.cast_nonneg _) (by norm_num),excess]

theorem Ages.cap30 (a : Ages n) (low : a.eligible.card ≤ 27)
    (width : a.bias ≤ 16/15) (excess : a.surcharge ≤ 1) : a.fits 30 := by
  have b : (a.eligible.card:ℚ) ≤ 27 := by exact_mod_cast low
  unfold fits
  push_cast
  linarith only [mul_le_mul width b (Nat.cast_nonneg _) (by norm_num),excess]

/-- The paid alias cannot support a marker in the first half. -/
theorem paidNearZero {i : Fin n} {e : Token} {b : ℕ}
    (paid : ∀ a,W a ≠ 0 → ClassAt k t r true (a i))
    (u : e ∈ tokens) (low : b < 12) (hit : Hits b e) : Local k t r W i e 0 := by
  intro a
  rw [zero_mul]
  apply sum_nonpos
  intro x _
  split
  · rename_i h
    have hx : W (Function.update a i x) = 0 := by
      by_contra nh
      have p := paid _ nh
      rw [Function.update_self] at p
      exact silent p u (Nat.zero_le b) low hit h
    rw [hx]
  exact le_rfl

#print axioms Ages.affords
#print axioms paidNearZero
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
