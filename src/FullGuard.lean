import RecoverFinish
import TrioExactPair
namespace Short2755.Primary.FullGuard
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

open Trio (Phys dest directNN number)
open TrioCross (amount lost)
open Shared
def second (n : ℕ) := law n (fun r => r^2)
def fee (n : ℕ) (z : ℚ) := best (z * Cert.exactMean n) (z^2 * second n)
variable (i : Fin 31) (B : Fin (load i) → Rank.Path) (R : Matrix (load i)) (p : Phys)
def multiplier := tilt (Trio.direct i B R p * Cert.exactMean (number i B R p))
    ((Trio.direct i B R p)^2 * second (number i B R p))
def trimmed := multiplier i B R p * Trio.direct i B R p
def diagCost := ∑ v, fee (number i B R v) (Trio.direct i B R v)
theorem trimLE : trimmed i B R p ≤ Trio.direct i B R p :=
  mul_le_of_le_one_left (directNN i B R p) (admissible _ _ (mul_nonneg (directNN i B R p) (Trio.meanNN _)))

theorem moments :
    umean (Light.Guards i) (fun a => Trio.part i B R p a (Trio.direct i B R)) =
      Trio.direct i B R p * Cert.exactMean (number i B R p) ∧
    umean (Light.Guards i) (fun a => (Trio.part i B R p a (Trio.direct i B R))^2) ≤
      (Trio.direct i B R p)^2 * second (number i B R p) := by
  simp only [Trio.part,umean_mul_left,mul_pow,number]
  constructor
  · exact congrArg (fun x => Trio.direct i B R p * x)
      ((Light.gateLaw i _ (dest i p) id).trans (Cert.actual _ (Cert.countBound i _ _)))
  · rw [Light.gateLaw i _ _ (fun x => x^2), second]
theorem diagBound :
    umean (Light.Guards i) (fun a => RootSize.diagonal (fun v => Trio.part i B R v a (Trio.direct i B R))
      (fun v => Trio.part i B R v a (trimmed i B R))) ≤ diagCost i B R := by
  unfold RootSize.diagonal diagCost
  rw [umean_sum]
  apply sum_le_sum
  intro v _
  have h := moments i B R v
  have e (a : Light.Guards i) : Trio.part i B R v a (trimmed i B R) =
      multiplier i B R v * Trio.part i B R v a (Trio.direct i B R) := by
    unfold Trio.part trimmed
    rw [mul_assoc]
  simp_rw [e]
  exact RootSize.singlePath _ _ _ h.1 h.2
def mixed := TrioCross.bill (dest i) (trimmed i B R) (GG i B)
theorem exactMixed :
    umean (Light.Guards i) (fun a => RootSize.interaction
      (fun v => Trio.part i B R v a (trimmed i B R))) = mixed i B R :=
  TrioCross.exactCross i B R (dest i) (trimmed i B R)
theorem guard (hi : layer i = 0) :
    umean (Light.Guards i) (fun a => price (observed i B (R,a))) ≤
    diagCost i B R + mixed i B R + lost i B R := by
  apply RootSize.residual (fun a => observed i B (R,a))
    (fun a p => Trio.part i B R p a (Trio.direct i B R))
    (fun a p => Trio.part i B R p a (trimmed i B R))
  · exact fun a => Trio.retain i B R a hi
  · intro a p
    exact mul_le_mul_of_nonneg_right (trimLE i B R p)
      (umean_nonneg fun g => by unfold gateScore; split <;> norm_num)
  · exact diagBound i B R
  · exact (exactMixed i B R).le
  · exact (TrioCross.missed i B R hi).le

def delta (p : Phys) := Trio.full i B R p - Trio.direct i B R p
def plus (p : Phys) := delta i B R p + 2 * trimmed i B R p
def total (t : Phys → ℚ) (a : Light.Guards i) := ∑ p, Trio.part i B R p a t
def penalty (a : Light.Guards i) :=
    total i B R (delta i B R) a * total i B R (plus i B R) a / (4*d .equal)
def square := (∑ p, ∑ q, delta i B R p * plus i B R q * GG i B (dest i p) (dest i q)) / (4*d .equal)
def cheaper := min (lost i B R) (square i B R)
theorem quadratic : umean (Light.Guards i) (penalty i B R) = square i B R := by
  unfold penalty total square
  simp only [div_eq_mul_inv,umean_mul_right]
  congr 1
  simp_rw [sum_mul,mul_sum,umean_sum]
  simp only [Trio.part,mul_mul_mul_comm (delta i B R _) _ (plus i B R _) _,umean_mul_left,Light.gatePair]

theorem localBound (hi : layer i = 0) :
    umean (Light.Guards i) (fun a => price (observed i B (R,a))) ≤
    diagCost i B R + mixed i B R + cheaper i B R := by
  rw [cheaper,add_min]
  refine le_min (guard i B R hi) ?_
  apply le_trans _ (add_le_add (add_le_add (diagBound i B R)
    (exactMixed i B R).le) (quadratic i B R).le)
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
  exact RepairPrice.trial (fun p => Trio.part i B R p a (Trio.direct i B R))
    (fun p => Trio.part i B R p a (trimmed i B R)) _ (fun p =>
    mul_le_mul_of_nonneg_right (trimLE i B R p)
      (umean_nonneg fun g => by unfold gateScore; split <;> norm_num))

theorem improved (hi : layer i = 0) :
    ActiveCert.cell i price ≤ TrioCross.amount i (diagCost i) + TrioCross.amount i (mixed i) + TrioCross.amount i (cheaper i) := by
  unfold ActiveCert.cell TrioCross.amount
  rw [byRoute,←mul_add,←mul_add,←umean_add,←umean_add]
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
  apply umean_mono
  intro v
  rw [umean_prod,←umean_add,←umean_add]
  exact umean_mono fun r => localBound i v r hi
#print axioms improved
end
end Short2755.Primary.FullGuard


namespace Short2755.Primary.RootGame.Recover
open Windows Credit Coverage Shared RateAudit Grid.Join.CoverageSplit Finset
open Grid.Join.CoverageSplit.RootInactive (both)
open Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert (cell)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

theorem thirteen (z : Row → ℚ)
    (pool : outside range13 z +
      (∑ i ∈ range13, TrioCross.amount i (FullGuard.diagCost i)) +
      (∑ i ∈ range13, TrioCross.amount i (FullGuard.mixed i)) +
      (∑ i ∈ range13, TrioCross.amount i (FullGuard.cheaper i)) ≤ 10704/10^6) :
    both tightG price + z tightG ≤ 10704/10^6 := by
  have add (x y u v t : ℚ) (a : y ≤ u + v + t) (b : x-y+u+v+t ≤ 10704/10^6) :
      x ≤ 10704/10^6 := by linarith
  have est := sum_le_sum (s:=range13) (fun i hi => FullGuard.improved i (range13width i hi).1)
  rw [sum_add_distrib,sum_add_distrib] at est
  exact add _ _ _ _ _ est pool
#print axioms thirteen
end
end Short2755.Primary.RootGame.Recover


namespace Short2755.Primary.FullGuard
open Grid.Join.CoverageSplit.Ledger.Terminal TrioCross
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
def keep (n : ℕ) := Trio.chosen (Cert.exactMean n) (second n)
theorem splitInteractions (i : Fin 31) :
    TrioCross.amount i (mixed i) = TrioCross.amount i (allCoins keep i) + TrioCross.amount i (fullEarlier keep i) :=
  exactSplit keep i
#print axioms splitInteractions
end
end Short2755.Primary.FullGuard
