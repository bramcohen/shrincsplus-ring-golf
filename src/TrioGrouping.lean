import TrioPath
import RootRouteAvgLight
namespace Short2755.Primary.Trio
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

variable (i : Fin 31) (B : Fin (load i) → Path) (R : Matrix (load i)) (p : Phys) (u : Fin 4)
theorem trace (r x d : ℕ) :
    through 16 (tag (variant p u) 0) r x d = through 16 (tag (liftPath p) 0) r x d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [through,through,ih]; rfl

theorem root (r : ℕ) : ownerAt 16 (tag (variant p u) 0) r = ownerAt 16 (tag (liftPath p) 0) r := by
  induction r with
  | zero =>
    change (p.1.val + 16*u.val)%16 = (p.1.val+16*0)%16
    omega
  | succ r ih => rw [ownerAt,ownerAt,ih,trace p u]

theorem tip (r d : ℕ) : endpoint 16 (variant p u) r d = endpoint 16 (liftPath p) r d := by
  unfold endpoint RootPrice.sib pos
  rw [root p u,trace p u]
  rfl

theorem owner (hi : layer i = 0) : Light.owner i (variant p u) = dest i p := by
  apply Fin.ext
  change ownerAt (16*2^layer i) (tag (variant p u) 0) 14 % 512 =
      ownerAt (16*2^layer i) (tag (liftPath p) 0) 14 % 512
  rw [hi,pow_zero,mul_one,root]

theorem frac (hi : layer i = 0) (s : Fin 14) :
    fraction i B (variant p u) s (R s) = fraction i B (liftPath p) s (R s) := by
  unfold fraction passBit localPass clear
  simp_rw [hi,pow_zero,mul_one,tip]

def full := Light.beforeGuard i B R (liftPath p) / 2^48
theorem direct_le : direct i B R p ≤ full i B R p := by
  have le (s : Fin 14) : cuts i B R p s ≤ fraction i B (liftPath p) s (R s) := by
    apply umean_mono
    intro a
    unfold passBit
    split
    next h => rw [if_pos (localOK h)]
    next => split <;> norm_num
  unfold direct full Light.beforeGuard
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (prod_le_prod (fun s _ => (limits i B R p s).1) (fun s _ => le s))
      (ActiveCert.positive i)) (by norm_num)

variable (a : Fin (load i) → Guard)
def part (f : Phys → ℚ) := f p * gateFraction i (affix B R) a (dest i p)
theorem whole (hi : layer i = 0) :
    observed i B (R,a) = ∑ p, part i B R p a (full i B R) := by
  have eq (v : Phys) (k : Fin 4) : Light.chunk i B R a (variant v k) =
      Light.chunk i B R a (liftPath v) := by
    unfold Light.chunk Light.beforeGuard
    simp_rw [owner i v k hi,frac i B R v k hi]
    rfl
  rw [Light.whole,←umean_equiv relabel,umean_prod]
  change umean Phys (fun v => umean (Fin 4) (fun k => Light.chunk i B R a (variant v k))) = _
  simp_rw [eq,umean_const]
  unfold umean
  rw [card,Nat.cast_pow,Nat.cast_ofNat,sum_div]
  apply sum_congr rfl
  intro v _
  unfold part full Light.chunk
  rw [div_mul_eq_mul_div]
  rfl

theorem retain (hi : layer i = 0) :
    (∑ p, part i B R p a (direct i B R)) ≤ observed i B (R,a) := by
  rw [whole i B R a hi]
  apply sum_le_sum
  intro v _
  exact mul_le_mul_of_nonneg_right (direct_le i B R v)
    (umean_nonneg fun g => by unfold gateScore; split <;> norm_num)
#print axioms whole
#print axioms retain
end
end Short2755.Primary.Trio
