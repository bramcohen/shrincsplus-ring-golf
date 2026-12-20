import Uniform2754IncompleteWaveRound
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
namespace EarlyCut
open Terminal
open _root_.Uniform2754.IncompleteRows (Row Roots lowerNode upperNode blocks)
open _root_.Uniform2754.IncompleteBlockFold
open _root_.Uniform2754.BlockFold (foldVal)
variable {B r : ℕ} {k : Fin 3}

def part (R : Roots) (a r e I J : ℕ) : ℚ≥0 :=
  2^(I*a + J*(a-4)) *
    ∑ j ∈ range (r+1), (I.choose (r-j) : ℚ≥0) * J.choose j *
      factor R r (4-a) j e

def chain (B : ℕ) := if B = 28 then [32,28] else [32]

def cost (A : Row t) (B r h e : ℕ) : ℚ≥0 :=
  (r.factorial:ℚ≥0) * (h-r).factorial / 2^(11*h) *
    ∑ s ∈ states 29, if s.k+s.a+(s.u+s.c+s.d) = h then
      waveWt (part A.roots (t+22-B) r e) s *
        foldVal (fun b => kernel (blocks b)) (chain B)
          (seed _root_.Uniform2754.IncompleteSeedForm.virt) s
    else 0

theorem costCurve (A : Row t) (B h : ℕ) (ne : r ≠ 1) (hi : r ≤ 28)
    (c : Checks A.roots) : Curve r (cost A B r h) := by
  unfold cost
  apply Curve.mul (Curve.const _ _)
  apply Curve.sum
  intro s _
  apply Curve.cond _ _ (Curve.const _ _)
  apply Curve.mul _ (Curve.const _ _)
  unfold waveWt
  apply Curve.mul _ (Curve.const _ _)
  unfold part
  apply Curve.mul (Curve.const _ _)
  apply Curve.sum
  intro j hj
  rw [mem_range] at hj
  exact (Curve.const _ _).mul (factorCurve c ne hi (by omega) (by omega))

theorem atNode (A : Row t) (r h e : ℕ) (branch : B = 28 ∨ B = 32) (nz : e ≠ 0) :
    cost A B r h e = endpoint A B r e h := by
  rcases branch with rfl | rfl <;>
    simp only [cost,chain,endpoint,component,if_true,show (32:ℕ) ≠ 28 by decide,if_false,
      _root_.Uniform2754.IncompleteRows.Counts.byWave,waveWt,part,
      _root_.Uniform2754.IncompleteRows.Counts.wavePart,factor,if_neg nz]

def Raw (A : Row t) (k : Fin 3) (n B : ℕ) :=
  ∀ u : Finset (Fin n), u.card ≠ 1 → ∀ s ∈ eligible u,
    assigned A.roots k B (t+11) u s ≤ cost A B u.card s.card 0

theorem fixedOfRaw (A : Row t) (branch : B = 28 ∨ B = 32)
    (hi : n ≤ 28) (checked : Checks A.roots) (paid : Raw A k n B) :
    FixedSets A k n B := by
  intro u ne s hs
  have little : u.card ≤ 28 := (show u.card ≤ n by simpa using card_le_univ u).trans hi
  have rel := costCurve A B s.card ne little checked
  have v := paid u ne s hs
  by_cases z : u.card = 0
  · simp only [Curve,if_pos z,atNode A _ _ _ branch (by decide : (4:ℕ) ≠ 0)] at rel
    simpa only [if_pos z] using v.trans rel
  have l : lowerNode u.card ≠ 0 := by unfold lowerNode; split_ifs <;> decide
  have b : upperNode u.card ≠ 0 := by unfold upperNode; split_ifs <;> decide
  simp only [Curve,if_neg z,atNode A _ _ _ branch l,atNode A _ _ _ branch b] at rel
  simp only [if_neg z]
  exact (pow_le_pow_left₀ (by positivity) v _).trans rel

#print axioms fixedOfRaw
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
