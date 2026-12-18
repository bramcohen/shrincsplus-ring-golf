import Uniform2754OutsideTripleAge
import Uniform2754OutsideTripleHistoricalOffer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
open Finset
noncomputable section
set_option maxHeartbeats 1200000

/-- The two lag maps can wrap around the ends of a padded time axis.
The release count at each source is paid once for each lag. -/
theorem schedule {I : Type} [Fintype I] {q : ℕ} (hq : 0 < q)
    (d r : I → ℕ) (s t : Equiv.Perm I)
    (w : ∀ i, Fin (d i) → Fin q → ℚ)
    (S : ∀ i, Finset (Fin (d i) → Fin q))
    (pos : ∀ i a h, 0 ≤ w i a h)
    (rows : ∀ i a, (∑ h,w i a h) ≤ (q:ℚ)+3*r (s i)+r (t i)) :
    (∏ i, ∑ f ∈ S i, ∏ a,w i a (f a)) ≤
      ∏ i, (q:ℚ)^d i * requests q (d i) * sendRelease q (r i) * anyRelease q (r i) := by
  have h (i) := (Historical.offer (r (s i)) (r (t i)) (w i) (S i)
    (pos i) (rows i)).trans (invoice hq _ _ _)
  apply (prod_le_prod (s:=univ) (fun i _ =>
    sum_nonneg (fun f _ => prod_nonneg (fun a _ => pos i a (f a)))) (fun i _ => h i)).trans_eq
  simp only [prod_mul_distrib]
  rw [Equiv.prod_comp s (fun i => sendRelease q (r i)),
    Equiv.prod_comp t (fun i => anyRelease q (r i))]

theorem Fpos (q a n : ℕ) : 0 < F (rate q a) n := by
  apply prod_pos
  intro i _
  unfold rate
  positivity

theorem Gpos (q a n : ℕ) : 0 < G (rate q a) n := by
  apply div_pos _ (Fpos ..)
  unfold rate
  positivity

theorem Gstep {a q : ℕ} (ha : 0 < a) (hq : 0 < q) (n : ℕ) :
    G (rate q a) (n+1) = G (rate q a) n * (1+1/((q:ℚ)/a+n))^(n+1) := by
  have p : 0 < rate q a n := by unfold rate; positivity
  have u : rate q a (n+1) / rate q a n = 1 + 1/((q:ℚ)/a+n) := by
    unfold rate
    push_cast
    field_simp
    ring
  rw [←u,div_pow,G,G,show F (rate q a) (n+1) = F (rate q a) n * rate q a n
      from prod_range_succ _ _,pow_succ (rate q a n)]
  have z := Fpos q a n
  field_simp

#print axioms schedule
#print axioms Gstep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
