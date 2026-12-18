import Uniform2754HighSourceRollingPools
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Finset
noncomputable section
set_option maxHeartbeats 2400000

structure Block where
  k : ℕ
  fresh : ℕ
  survivors : ℕ
  marks : ℕ
  early : ℕ
  returns : ℕ
  rank : ℚ
  marker : ℚ

def Block.opened (w : Block) := w.k+w.fresh
def Block.departures (w : Block) := w.opened-w.survivors
def Block.valid (w : Block) :=
  w.survivors≤w.opened ∧ w.early≤w.marks ∧ w.returns≤w.marks ∧
    0≤w.rank ∧ 0≤w.marker

def changed (endBlock : Bool) (w : Block) (p : Census) (j l : ℕ) : Census :=
  ⟨w.k,w.fresh+w.early,w.marks-w.early+p.a+(if endBlock then p.b-j else 0),
    if endBlock then 0 else p.b-j,p.c+p.d-l⟩

def admissible (w : Block) (p : Census) (j l : ℕ) :=
  p.centers=w.survivors ∧ j≤p.b ∧ l≤p.c+p.d ∧
  w.returns ≤ j+l ∧ j+l-w.returns ≤ w.departures

theorem conservation {w : Block} (v : w.valid) {p : Census} {j l : ℕ}
    (m : admissible w p j l) (e : Bool) :
    (changed e w p j l).load = p.load +
      (w.departures-(j+l-w.returns)) + (w.marks-w.returns) := by
  unfold admissible Block.valid Block.departures Block.opened at *
  unfold Census.load changed
  cases e <;> simp <;> omega

def release (e : Bool) (w : Block) (n : ℕ) : ℚ :=
  (w.departures.choose n:ℚ) * (1/(if e then 256 else 512):ℚ)^n

def localFee (e : Bool) (w : Block) (n : ℕ) :=
  w.rank*w.marker*release e w (n-w.returns)

theorem releaseNN (e : Bool) (w : Block) (n : ℕ) : 0≤release e w n := by
  cases e <;> simp only [release,Bool.false_eq_true,if_true,if_false] <;> positivity

theorem localNN (e : Bool) {w : Block} (v : w.valid) (n : ℕ) :
    0≤localFee e w n := mul_nonneg (mul_nonneg v.2.2.2.1 v.2.2.2.2) (releaseNN e w _)

open scoped Classical
def advance (e : Bool) (w : Block) (p z : Census) (j l : ℕ) :=
  if admissible w p j l ∧ changed e w p j l=z then localFee e w (j+l) else 0

theorem advanceNN (e : Bool) {w : Block} (v : w.valid) (p z : Census) (j l : ℕ) :
    0≤advance e w p z j l := by
  rw [advance]
  split
  · exact localNN e v _
  exact le_rfl
#print axioms conservation
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
