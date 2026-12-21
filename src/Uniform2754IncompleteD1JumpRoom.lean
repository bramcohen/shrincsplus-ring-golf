import Uniform2754IncompleteD1JumpWide

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (foldNat)
set_option Elab.async false
set_option exponentiation.threshold 2000000
set_option maxRecDepth 16000
set_option maxHeartbeats 80000000

def jumpFits (u q : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => jumpFits u q k && Nat.blt (foldNat (quietPaid u q k) (k+1)) (2^384)

theorem jumpFitsRoom {u q n : ℕ} (ok : jumpFits u q n = true)
    (k : ℕ) (hk : k < n) : jumpRoom u q k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [jumpFits,Bool.and_eq_true,Nat.blt_eq] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|lt
    · unfold jumpRoom
      exact Nat.mul_lt_mul_of_pos_right ok.2 (by positivity : 0 < (2:ℕ)^192)
    exact ih ok.1 lt

def jumpAll (u : ℕ) : ℕ → Bool
  | 0 => true
  | q+1 => jumpAll u q && jumpFits u q (q+1)

theorem jumpAllEq {u n : ℕ} (ok : jumpAll u n = true) (q : ℕ) (hq : q < n) :
    jumpFits u q (q+1) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [jumpAll,Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hq) with rfl|lt
    · exact ok.2
    exact ih ok.1 lt

theorem jumpAllSucc {u q : ℕ} (prev : jumpAll u q = true)
    (row : jumpFits u q (q+1) = true) : jumpAll u (q+1) = true := by
  rw [jumpAll,prev,row]; rfl

theorem jump16 : jumpAll 16 29 = true := by
  iterate 29 refine jumpAllSucc ?_ (by decide +kernel)
  rfl

theorem jump32 : jumpAll 32 29 = true := by
  iterate 29 refine jumpAllSucc ?_ (by decide +kernel)
  rfl

theorem jump64 : jumpAll 64 29 = true := by
  iterate 29 refine jumpAllSucc ?_ (by decide +kernel)
  rfl

theorem jumpReady {q u : ℕ} (hq : q ≤ 28) (hu : u = 16 ∨ u = 32 ∨ u = 64)
    (k : ℕ) (hk : k ≤ q) : jumpRoom u q k := by
  have all : jumpAll u 29 = true := by
    rcases hu with rfl|rfl|rfl
    · exact jump16
    · exact jump32
    exact jump64
  exact jumpFitsRoom (jumpAllEq all q (Nat.lt_succ_of_le hq)) k (Nat.lt_succ_of_le hk)

#print axioms jumpReady
#print axioms jumpFitsRoom
#print axioms jump16
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
