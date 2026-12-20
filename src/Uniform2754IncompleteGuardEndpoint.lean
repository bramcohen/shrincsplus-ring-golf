import Uniform2754IncompleteGuardCenters
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace GuardTile
open PhysicalRanks Partial
variable {H : Type} [Fintype H] [DecidableEq H]
open _root_.Uniform2754.IncompleteEndFold (lin cut44)
open _root_.Uniform2754.IncompleteRows (Row price)
theorem chooseFact {d h : ℕ} (le : d ≤ h) :
    (h.choose d : ℚ) * d.factorial * (h-d).factorial = h.factorial := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial le

theorem priceAt (p : ℚ≥0 × ℚ≥0) (r : ℕ) (small : Fintype.card H ≤ 4) :
    ((Fintype.card H).factorial : ℚ) *
      (cut44 (fun d m => _root_.Uniform2754.IncompleteRows.fee d m / d.factorial)
        p (Fintype.card H) r : ℚ) =
    pool H * (lin 1 p (Fintype.card H) (Fintype.card H) r : ℚ) := by
  rw [IncompleteGuard.cutPrice _ _ _ small,poolSum,mul_sum,sum_mul]
  apply sum_congr rfl
  intro d hd
  have le := Nat.le_of_lt_succ (mem_range.mp hd)
  rw [←chooseFact le]
  have p1 : (0:ℚ) < d.factorial := by positivity
  have p2 : (0:ℚ) < (Fintype.card H-d).factorial := by positivity
  field_simp


def scale (p : ℚ≥0 × ℚ≥0) (h r : ℕ) : ℚ :=
  (p.1 : ℚ)^(h-r) * (p.2 : ℚ)^r / 2^(11*h)

theorem endpointEq (A : Row t) (r e : ℕ) (small : Fintype.card H ≤ 4) (le : r ≤ Fintype.card H) :
    (endpoint A 44 r e (Fintype.card H) : ℚ) =
      pool H * scale (_root_.Uniform2754.IncompleteRows.price A.roots (t+22-44) e 0) (Fintype.card H) r := by
  let p := _root_.Uniform2754.IncompleteRows.price A.roots (t+22-44) e 0
  have eq := priceAt p r small
  simp only [lin,if_true,one_mul] at eq
  push_cast at eq
  have den : (0:ℚ) < (Fintype.card H).factorial := by positivity
  apply mul_left_cancel₀ den.ne'
  simp only [endpoint,component,show (44:ℕ) ≠ 28 by decide,show (44:ℕ) ≠ 32 by decide,
    if_false,_root_.Uniform2754.IncompleteRows.byEnd,if_true]
  simp only [NNRat.cast_div,NNRat.cast_mul,NNRat.cast_pow,NNRat.cast_natCast,NNRat.cast_ofNat]
  rw [mul_left_comm,eq]
  unfold scale
  rw [←chooseFact le]
  dsimp only [p]
  ring

#print axioms endpointEq
end GuardTile
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
