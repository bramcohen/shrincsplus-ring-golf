import TrioGroups
import TrioCharge
namespace Short2755.Primary.TrioCross
open Shared Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open Grid.Join.CoverageSplit.Ledger.Terminal.Rank
open _root_.Short2755.Primary.Grid.Join.Measure
open Trio (Phys dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem term {A : Type} [Fintype A] (f : A → ℚ) (m s : ℚ) (N : ℕ)
    (hm : umean A f = m) (hs : umean A (fun a => (f a)^2) ≤ s) :
    let t := tilt m (N*s)
    umean A (fun a => f a - t * f a + N * (t * f a)^2/(4*d .equal)) ≤ best m (N*s) := by
  intro t
  have hd := (repricing .equal).1
  have e (a : A) : f a - t * f a + N * (t * f a)^2/(4*d .equal) =
      (1-t)*f a + (t^2/(4*d .equal))*(N*(f a)^2) := by ring
  simp_rw [e,umean_add,umean_mul_left,hm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
     (Nat.cast_nonneg N)) (show 0 ≤ t^2/(4*d .equal) by positivity))

variable (i : Fin 31) (B : Fin (load i) → Rank.Path) (R : Matrix (load i))
    (N : ℕ) (p : Phys)
def avg := Trio.direct i B R p * Cert.exactMean (Trio.number i B R p)
def sqr := (Trio.direct i B R p)^2 * RootSize.second (Trio.number i B R p)
def t := tilt (avg i B R p) (N * sqr i B R p)
def cut := t i B R N p * Trio.direct i B R p

theorem bounds : 0 ≤ cut i B R N p ∧ cut i B R N p ≤ Trio.direct i B R p := by
  have hm : 0 ≤ avg i B R p := mul_nonneg (Trio.directNN i B R p) (Trio.meanNN _)
  have hs : 0 ≤ sqr i B R p := mul_nonneg (sq_nonneg _) (Trio.squareNN _)
  exact ⟨mul_nonneg (Trio.posTilt hm (mul_nonneg (Nat.cast_nonneg N) hs)) (Trio.directNN i B R p),
    mul_le_of_le_one_left (Trio.directNN i B R p) (admissible _ _ hm)⟩

def cost := ∑ p, best (avg i B R p) (N * sqr i B R p)
def far := (∑ p, ∑ q, if frontKey N p = frontKey N q then 0 else
    cut i B R N p * cut i B R N q * kernel i B (dest i p) (dest i q)) / (4*d .equal)

def v (a : Light.Guards i) (p : Phys) := Trio.part i B R p a (cut i B R N)
def f (a : Light.Guards i) (p : Phys) := Trio.part i B R p a (Trio.direct i B R)
theorem outer :
    umean (Light.Guards i) (fun a => outside (frontKey N) (v i B R N a)/(4*d .equal)) ≤
    far i B R N := by
  have hd := (repricing .equal).1
  simp only [outside,far,div_eq_mul_inv,umean_mul_right,umean_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro q _
  by_cases h : frontKey N p = frontKey N q
  · simp only [h,if_true,umean_const,le_refl]
  simp only [if_neg h]
  change umean (Light.Guards i) (fun a => part i B R (dest i) (cut i B R N) a p *
      part i B R (dest i) (cut i B R N) a q) ≤ _
  rw [fixedPair]
  exact mul_le_mul_of_nonneg_left (dominate i B _ _) (mul_nonneg (bounds i B R N p).1 (bounds i B R N q).1)

theorem inner :
    umean (Light.Guards i) (fun a => ∑ p, (f i B R a p - v i B R N a p +
      N * (v i B R N a p)^2 / (4*d .equal))) ≤ cost i B R N := by
  rw [umean_sum]
  apply sum_le_sum
  intro p _
  have e (a : Light.Guards i) : v i B R N a p = t i B R N p * f i B R a p := by
    unfold v f Trio.part cut
    rw [mul_assoc]
  simp_rw [e]
  have h := Trio.moments i B R p
  exact term (fun a => f i B R a p) _ _ N h.1 h.2

theorem localBound (hi : layer i = 0) (hn : 0 < N) :
    umean (Light.Guards i) (fun a => price (observed i B (R,a))) ≤
    cost i B R N + far i B R N + lost i B R := by
  have h (a : Light.Guards i) (p : Phys) : v i B R N a p ≤ f i B R a p :=
    mul_le_mul_of_nonneg_right (bounds i B R N p).2 (umean_nonneg fun g => by unfold gateScore; split <;> norm_num)
  have k := umean_mono fun a => grouped _ (short N hn) _ (f i B R a) (v i B R N a)
    (Trio.retain i B R a hi) (h a)
  rw [umean_add,umean_add] at k
  exact k.trans (add_le_add (add_le_add (inner i B R N) (outer i B R N)) (missed i B R hi).le)
#print axioms localBound
end
end Short2755.Primary.TrioCross
