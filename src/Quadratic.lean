import TrioCharge
namespace Short2755.Primary.RepairPrice
open Shared Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open Grid.Join.CoverageSplit.Ledger.Terminal.Rank
open _root_.Short2755.Primary.Grid.Join.Measure
open Trio (Phys dest direct trimmed)
open TrioCross (kernel amount mixed lost)
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 13000

theorem trial {J : Type} [Fintype J] (f g : J → ℚ) (x : ℚ) (h : ∀ j, g j ≤ f j) :
    price ((∑ j, f j) + x) ≤ RootSize.diagonal f g + RootSize.interaction g +
      x * (x + 2 * ∑ j, g j) / (4*d .equal) := by
  apply (optimal (add_le_add (sum_le_sum (fun j _ => h j)) (le_refl x))).trans
  unfold RootSize.diagonal RootSize.interaction
  rw [sum_add_distrib,sum_sub_distrib,←sum_div]
  exact le_of_eq (by ring)

variable (i : Fin 31) (B : Fin (load i) → Rank.Path) (R : Matrix (load i))
def delta (p : Phys) := Trio.full i B R p - Trio.direct i B R p
def plus (p : Phys) := delta i B R p + 2 * trimmed i B R p
def total (t : Phys → ℚ) (a : Light.Guards i) := ∑ p, Trio.part i B R p a t
def penalty (a : Light.Guards i) :=
    total i B R (delta i B R) a * total i B R (plus i B R) a / (4*d .equal)
def square := (∑ p, ∑ q, delta i B R p * plus i B R q * kernel i B (dest i p) (dest i q)) / (4*d .equal)
def cheaper := min (lost i B R) (square i B R)
theorem quadratic : umean (Light.Guards i) (penalty i B R) ≤ square i B R := by
  have hd := (repricing .equal).1
  have nn (p : Phys) : 0 ≤ delta i B R p := sub_nonneg.mpr (Trio.direct_le i B R p)
  have np (p : Phys) : 0 ≤ plus i B R p := add_nonneg (nn p) (mul_nonneg (by norm_num) (Trio.trimNN i B R p))
  unfold penalty total square
  simp only [div_eq_mul_inv,umean_mul_right]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simp_rw [sum_mul,mul_sum,umean_sum]
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro q _
  simp only [Trio.part,mul_mul_mul_comm (delta i B R p) _ (plus i B R q),umean_mul_left,Light.gatePair]
  exact mul_le_mul_of_nonneg_left (TrioCross.dominate i B _ _) (mul_nonneg (nn p) (np q))

theorem localBound (hi : layer i = 0) :
    umean (Light.Guards i) (fun a => price (observed i B (R,a))) ≤
    Trio.diagCost i B R + mixed i B R + cheaper i B R := by
  rw [cheaper,add_min]
  refine le_min (TrioCross.guard i B R hi) ?_
  apply le_trans _ (add_le_add (add_le_add (Trio.diagBound i B R)
    (TrioCross.billed i B R (dest i) (trimmed i B R) (Trio.trimNN i B R))) (quadratic i B R))
  rw [←umean_add,←umean_add]
  apply umean_mono
  intro a
  have e : observed i B (R,a) = total i B R (Trio.direct i B R) a + total i B R (delta i B R) a := by
    rw [Trio.whole i B R a hi]
    unfold total
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro p _
    unfold Trio.part delta
    ring
  have y : total i B R (plus i B R) a =
      total i B R (delta i B R) a + 2 * total i B R (trimmed i B R) a := by
    unfold total
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro p _
    unfold Trio.part plus
    ring
  rw [e,penalty,y]
  exact trial (fun p => Trio.part i B R p a (Trio.direct i B R))
    (fun p => Trio.part i B R p a (trimmed i B R)) _ (fun p =>
    mul_le_mul_of_nonneg_right (Trio.trimLE i B R p)
      (umean_nonneg fun g => by unfold gateScore; split <;> norm_num))

theorem improved (hi : layer i = 0) :
    ActiveCert.cell i price ≤ TrioCross.amount i (Trio.diagCost i) + TrioCross.amount i (mixed i) + TrioCross.amount i (cheaper i) := by
  unfold ActiveCert.cell TrioCross.amount
  rw [byRoute,←mul_add,←mul_add,←umean_add,←umean_add]
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
  apply umean_mono
  intro v
  rw [umean_prod,←umean_add,←umean_add]
  exact umean_mono fun r => localBound i v r hi
#print axioms improved
end
end Short2755.Primary.RepairPrice
