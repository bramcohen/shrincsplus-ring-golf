import Uniform2752RetainedTimeline

/-! RetainedContact2752 §8. Compare the same physical contribution
with the empty guard and with the ordered column witnesses. Keep
the count for each shift tuple up to the use of the physical cap. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Physical.Data
open Finset FirstCover
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {q : ℕ} (p : Data q)

def rate (t : p.Timeline) := (p.terminalRate t : ℚ) / 2048

theorem scale (k : Fin 3) (j : ℕ) (t : p.Timeline) (n : ℕ) :
    mixture p.initial j (p.price k j t n) =
      mixture p.initial j (p.price k j t 0) * p.rate t ^ n := by
  have eq (c : Change) : p.price k j t n c = p.price k j t 0 c * p.rate t ^ n := by
    unfold price factor rate
    rw [pow_zero]
    ring
  simp only [mixture,Front.total,eq,add_mul,sum_mul,mul_assoc]

variable [Fintype p.Shift]

def denom (h n : ℕ) : ℚ := 1020^(1+h+n) * n.factorial

def guard (t : p.Timeline) (h : ℕ) (count : ∀ n : Fin 5, (Fin n.val → p.Shift) → ℕ) :=
  min 1 (∑ n : Fin 5, ((∑ δ, count n δ : ℕ) : ℚ) * p.rate t ^ n.val / denom h n.val)

def groupedBill (k : Fin 3) (j : ℕ) (b : Bool) (t : p.Timeline)
    (S : Finset (Fin q)) (n : Fin 5) (δ : Fin n.val → p.Shift) :=
  ∑ xs ∈ p.routes with p.triple xs = b, avg (p.routeAt k j t S δ xs)

theorem guarded {k : Fin 3} {e j : ℕ} {b : Bool} (hj : j < 36)
    (cap : p.physicalCap k e j b) (t : p.Timeline) (ht : p.admissible k e t)
    (S : Finset (Fin q)) (hs : S.card = p.incoming t)
    (h : ℕ) (count : ∀ n : Fin 5, (Fin n.val → p.Shift) → ℕ)
    {x : ℚ} (nn : 0 ≤ x)
    (bare : x ≤ p.groupedBill k j b t S 0 Fin.elim0)
    (columns : x ≤ ∑ n : Fin 5, ∑ δ, (count n δ : ℚ) / denom h n.val *
      p.groupedBill k j b t S n δ) :
    x ≤ mixture p.initial j (p.price k j t 0) * p.guard t h count := by
  have base : x ≤ mixture p.initial j (p.price k j t 0) :=
    bare.trans (p.grouped hj cap t ht S hs 0 Fin.elim0)
  unfold guard
  refine min_guard _ (nn.trans base) base (columns.trans ?_)
  refine sum_le_sum fun n _ => ?_
  rw [Nat.cast_sum,sum_mul,sum_div,mul_sum]
  refine sum_le_sum fun δ _ => ?_
  have pos : 0 ≤ (count n δ : ℚ) / denom h n.val := by unfold denom; positivity
  refine (mul_le_mul_of_nonneg_left (p.grouped hj cap t ht S hs n δ) pos).trans_eq ?_
  rw [scale]
  ring

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Physical.Data
