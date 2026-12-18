import RootPrefixPrice
namespace Short2755.Primary.RootSize
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit.Ledger
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
variable {A J : Type} [Fintype A] [Fintype J]
def share (x : ℚ) := price x / x

theorem tiltShare {x t : ℚ} (hx : 0 ≤ x) (ht : t ≤ 1) :
    share x ≤ 1-t + t^2/(4*d .equal)*x := by
  rcases hx.eq_or_lt with e|e
  · subst x
    simp only [share,div_zero,mul_zero,add_zero]
    exact sub_nonneg.mpr ht
  apply (div_le_iff₀ e).mpr
  apply (optimal (show t*x ≤ x by simpa using mul_le_mul_of_nonneg_right ht hx)).trans
  exact le_of_eq (by ring)

theorem splitPrice (x : ℚ) (f : J → ℚ) (h : ∑ j, f j = x) :
    price x = ∑ j, f j * share x := by
  rw [←sum_mul,h]
  by_cases e : x=0
  · have hd := (repricing .equal).1
    rw [e]
    simp [price,clip,min_eq_left (show (0:ℚ) ≤ 2*d .equal by positivity)]
  unfold share
  field_simp

theorem one (x y : A → ℚ) (hx : ∀ a, 0 ≤ x a) (hy : ∀ a, 0 ≤ y a)
    {m s : ℚ} (hm : umean A y ≤ m) (hs : umean A (fun a => y a * x a) ≤ s) :
    umean A (fun a => y a * share (x a)) ≤ best m s := by
  have hd := (repricing .equal).1
  have ht := admissible m s ((umean_nonneg hy).trans hm)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ht))
    (mul_le_mul_of_nonneg_left hs (show 0 ≤ (tilt m s)^2/(4*d .equal) by positivity)))
  rw [←umean_mul_left,←umean_mul_left,←umean_add]
  apply umean_mono
  intro a
  apply (mul_le_mul_of_nonneg_left (tiltShare (hx a) ht) (hy a)).trans
  exact le_of_eq (by ring)

theorem byClass (x : A → ℚ) (f : J → A → ℚ)
    (h : ∀ a, ∑ j, f j a = x a) (nn : ∀ j a, 0 ≤ f j a)
    (m s : J → ℚ) (hm : ∀ j, umean A (f j) ≤ m j)
    (hs : ∀ j, umean A (fun a => f j a * x a) ≤ s j) :
    umean A (fun a => price (x a)) ≤ ∑ j, best (m j) (s j) := by
  have eq (a : A) := splitPrice (x a) (fun j => f j a) (h a)
  simp_rw [eq,umean_sum]
  exact sum_le_sum fun j _ => one x (f j) (fun a =>
    (sum_nonneg fun i _ => nn i a).trans_eq (h a)) (nn j) (hm j) (hs j)

theorem cell (i : Fin 31) (f : J → Hist i → ℚ)
    (h : ∀ a, ∑ j, f j a = obs i a) (nn : ∀ j a, 0 ≤ f j a)
    (m s : J → ℚ) (hm : ∀ j, umean (Hist i) (f j) ≤ m j)
    (hs : ∀ j, umean (Hist i) (fun a => f j a * obs i a) ≤ s j) :
    umean (Hist i) (fun a => price (obs i a)) ≤ ∑ j, best (m j) (s j) :=
  byClass _ f h nn m s hm hs
#print axioms cell
end
end Short2755.Primary.RootSize
