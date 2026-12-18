import Uniform2754RimArithmeticFusionRun
import Uniform2754RimArithmeticEndReducedGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

def trim (n : ℕ) : Moments := fun v i j =>
  if i+j ≤ n then reducedGuard v i j / 1020^(78-n) else 0

theorem trim_eq {n i j : ℕ} (v : Cut) (hn : n ≤ 78) (hij : i+j ≤ n) :
    trim n v i j = Cap.guards n v i j := by
  rw [trim,if_pos hij,reducedGuard_eq,Cap.guards_eq n v i j hij hn,
    Int.mul_ediv_cancel_left _ (by positivity)]

def verify (n w : ℕ) (R : Rows) (P : Shelf) :=
  R.all fun z => (List.range (n+1)).all fun j =>
    decide (source (2^w) n (fun i => trim n z.1 i j) = P z.1 j)

theorem verify_ok {n w b : ℕ} {L : Pool.Hist (Cut × ℕ)} {P : Shelf}
    (A : ℕ) (e : verify n w (Pool.grouped L) P = true) (hb : b ≤ n) :
    Valid (2^w) n (fun i => Adaptive.message L A (trim n) i b)
       (weights A (Pool.grouped L) b P) := by
  simp only [← message_eq, weights,Pool.merge]
  apply total_ok
  intro z hz
  apply total_ok
  intro j hj
  apply scale_ok
  have hj' := List.mem_range.mp hj
  have h := List.all_eq_true.mp (List.all_eq_true.mp e z hz) j (List.mem_range.mpr (by omega))
  rw [←of_decide_eq_true h]
  exact source_ok _ _ _

theorem piece_guard {n c h : ℕ} (L : Pool.Hist (Cut × ℕ)) (A : ℕ) (p : Pattern)
    (hn : n ≤ 78) (hh : c+h ≤ n) :
    Adaptive.piece (Adaptive.full n) p c (Adaptive.message L A (Cap.guards n)) h =
    Adaptive.piece (Adaptive.full n) p c (Adaptive.message L A (trim n)) h := by
  unfold Adaptive.piece
  apply congrArg List.sum
  apply List.map_congr_left
  intro f hf
  have := List.mem_range.mp hf
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  congr 1
  unfold Adaptive.message Pool.eval
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  congr 1
  unfold Adaptive.conv
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  rw [trim_eq _ hn (by omega)]
#print axioms piece_guard
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
