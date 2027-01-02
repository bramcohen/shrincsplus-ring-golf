import Uniform2754HighSourceRolling
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Finset
noncomputable section
set_option maxHeartbeats 2600000
section
def weight (b c d j r s : ℕ) :=
  ((j+(r+s)).factorial:ℚ) * b.choose j * c.choose r * d.choose s * (1/3:ℚ)^s

def phi (c d l : ℕ) :=
  ∑ r ∈ range (c+1),∑ s ∈ range (d+1),if r+s=l then
    (c.choose r:ℚ) * d.choose s * (1/3:ℚ)^s else 0

def reuse (b c d j l : ℕ) := ((j+l).factorial:ℚ) * b.choose j * phi c d l

theorem weights {X : Type} (B C D : Finset X) (j r s : ℕ) :
    (∑ b ∈ B.powersetCard j,∑ c ∈ C.powersetCard r,∑ d ∈ D.powersetCard s,
      ((b.card+(c.card+d.card)).factorial:ℚ) * (1/3:ℚ)^d.card) =
    weight B.card C.card D.card j r s := by
  calc
    _ = ∑ _b ∈ B.powersetCard j,∑ _c ∈ C.powersetCard r,∑ _d ∈ D.powersetCard s,
          ((j+(r+s)).factorial:ℚ)*(1/3:ℚ)^s := by
      refine sum_congr rfl (fun b hb => sum_congr rfl (fun c hc => sum_congr rfl (fun d hd => ?_)))
      rw [(mem_powersetCard.mp hb).2,(mem_powersetCard.mp hc).2,(mem_powersetCard.mp hd).2]
    _ = _ := by simp only [sum_const,card_powersetCard,nsmul_eq_mul,weight];ring

theorem splitFee (b c d j l : ℕ) :
    reuse b c d j l = ∑ r ∈ range (c+1),∑ s ∈ range (d+1),
      if r+s=l then weight b c d j r s else 0 := by
  unfold reuse phi
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  by_cases e : r+s=l
  · rw [if_pos e,if_pos e,weight,e];ring
  simp only [if_neg e,mul_zero]

theorem positive (b c d j l : ℕ) : 0≤reuse b c d j l := by
  rw [splitFee]
  exact sum_nonneg fun r _ => sum_nonneg fun s _ => by unfold weight;split <;> positivity

theorem merged (b c d j : ℕ) (F : ℕ → ℚ) :
    ∑ l ∈ range (c+d+1), reuse b c d j l * F l =
      ∑ r ∈ range (c+1),∑ s ∈ range (d+1), weight b c d j r s * F (r+s) := by
  simp only [splitFee,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  have e : r+s ∈ range (c+d+1) := by simp only [mem_range] at *;omega
  simp [e,show r+s<c+d+1 from mem_range.mp e]
#print axioms weights
#print axioms merged
end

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
