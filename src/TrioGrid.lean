import TrioConvex
import TrioKnots
namespace Short2755.Primary.Trio
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def norm (m s : ℚ) (l : List Knot) (i : ℕ) :=
  (l.map Knot.val).prod * best m ((l.map Knot.val).prod * (rho^i*s))
def grid (m s : ℚ) : List Knot → ℕ → ℚ
  | [], i => best m (rho^i*s)
  | k::l, i =>
    (k.t*rho^k.j) * grid m s l (min 242 (i+k.j)) +
    ((1-k.t)*rho^(k.j+1)) * grid m s l (min 242 (i+(k.j+1)))

theorem prodNN (l : List Knot) : 0 ≤ (l.map Knot.val).prod := by
  induction l with
  | nil => exact zero_le_one
  | cons k l ih => exact mul_nonneg k.nn ih

theorem saturate {m s : ℚ} (hm : 0 ≤ m) (hs : 0 ≤ s) (l : List Knot) (i : ℕ) :
    norm m s l i ≤ norm m s l (min 242 i) := by
  have rp := rhoP
  unfold norm
  apply mul_le_mul_of_nonneg_left _ (prodNN l)
  rw [mul_left_comm _ (rho^i),mul_left_comm _ (rho^(min 242 i))]
  exact unitMono hm (mul_nonneg (prodNN l) hs) (by positivity)
    (pow_le_pow_of_le_one rp.le rhoL.le (min_le_right _ _))

theorem oneStep {m s : ℚ} (hm : 0 ≤ m) (hs : 0 ≤ s)
    (l : List Knot) (k : Knot) (i : ℕ) :
    norm m s (k::l) i ≤ (k.t*rho^k.j)*norm m s l (i+k.j) +
      ((1-k.t)*rho^(k.j+1))*norm m s l (i+(k.j+1)) := by
  let v := (l.map Knot.val).prod
  have hp : 0 ≤ v := prodNN l
  have rp := rhoP
  have e (j : ℕ) : cost m (rho^i*s) (rho^j*v) = rho^j * norm m s l (i+j) := by
    rw [scaled hm (by positivity) (by positivity)]
    unfold norm
    rw [pow_add,show rho^j*v*(rho^i*s) = v*(rho^i*rho^j*s) by ring]
    change rho^j*v * _ = rho^j*(v*_)
    rw [mul_assoc]
  have h := mix hm (show 0 ≤ rho^i*s by positivity)
    (show 0 ≤ rho^k.j*v by positivity) (show 0 ≤ rho^(k.j+1)*v by positivity)
    k.t0 (sub_nonneg.mpr k.t1) (by ring)
  rw [e,e,←mul_assoc k.t _ v,←mul_assoc (1-k.t) _ v,←mul_assoc k.t,←mul_assoc (1-k.t)] at h
  rw [←add_mul,scaled hm (show 0 ≤ rho^i*s by positivity) (mul_nonneg (show 0 ≤ k.t*rho^k.j+(1-k.t)*rho^(k.j+1) from k.nn) hp)] at h
  exact h

theorem enclose {m s : ℚ} (hm : 0 ≤ m) (hs : 0 ≤ s) (l : List Knot) (i : ℕ) :
    norm m s l i ≤ grid m s l i := by
  induction l generalizing i with
  | nil => simp [norm,grid]
  | cons k l ih =>
    rw [grid]
    apply (oneStep hm hs l k i).trans
    have h (j : ℕ) := (saturate hm hs l j).trans (ih _)
    exact add_le_add
      (mul_le_mul_of_nonneg_left (h _) (mul_nonneg k.t0 (pow_nonneg rhoP.le _)))
      (mul_le_mul_of_nonneg_left (h _) (mul_nonneg (sub_nonneg.mpr k.t1) (pow_nonneg rhoP.le _)))

theorem boundGrid (n : ℕ) (z : ℚ) (hz : 0 ≤ z) (l : List Knot) :
    fee n (z * (l.map Knot.val).prod) ≤
      z * grid (Cert.exactMean n) (z*RootSize.second n) l 0 := by
  have nn := meanNN n
  have ss := squareNN n
  change cost (Cert.exactMean n) (RootSize.second n) (z * (l.map Knot.val).prod) ≤ _
  rw [scaled nn ss (mul_nonneg hz (prodNN l))]
  apply le_trans _ (mul_le_mul_of_nonneg_left (enclose nn (mul_nonneg hz ss) l 0) hz)
  unfold norm
  rw [pow_zero,one_mul,mul_assoc,mul_assoc z, mul_left_comm z (l.map Knot.val).prod (RootSize.second n)]
#print axioms boundGrid
end
end Short2755.Primary.Trio
