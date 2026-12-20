import Uniform2754IncompleteRoleCounts
import Uniform2754IncompleteFoldCounts
import Uniform2754IncompleteChords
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
open _root_.Uniform2754.IncompleteRows (Row Roots chord suffixChord lowerNode upperNode byEnd)
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

def component (A : Row t) (B r e h : ℕ) : ℚ≥0 :=
  let a := t+22-B
  if B = 28 then _root_.Uniform2754.IncompleteRows.Counts.byWave A.roots a e r [32,28] h
  else if B = 32 then _root_.Uniform2754.IncompleteRows.Counts.byWave A.roots a e r [32] h
  else byEnd A.roots A.rho B a e r h

def nodeCost (A : Row t) (n B r e : ℕ) :=
  ∑ h ∈ range 29, _root_.Uniform2754.IncompleteRows.names n h r * component A B r e h

theorem decompose (A : Row t) (B : ℕ) (hi : n ≤ 28) {r : ℕ} (hr : r ≤ n) :
    suffixPrice A n B r = chord A.roots r (nodeCost A n B r) := by
  unfold suffixPrice
  apply congrArg (chord A.roots r)
  funext e
  by_cases b : B = 28
  · simp only [nodeCost,component,if_pos b]
    exact _root_.Uniform2754.IncompleteRows.Counts.waveCount _ hi _ _ _ _
  by_cases c : B = 32
  · simp only [nodeCost,component,if_neg b,if_pos c]
    exact _root_.Uniform2754.IncompleteRows.Counts.waveCount _ hi _ _ _ _
  simp only [nodeCost,component,if_neg b,if_neg c]
  exact _root_.Uniform2754.IncompleteRows.endCount _ _ _ _ _ _ _ (hr.trans hi)

def assigned (R : Roots) (k : Fin 3) (B t : ℕ) (u s : Finset (Fin n)) : ℚ≥0 :=
  ⟨∑ e ∈ inventory B s, roleWeight R k B t u s e, by
    apply sum_nonneg
    intro e _
    unfold roleWeight fee base lagPrice
    exact mul_nonneg (by positivity) (probNN _)⟩

def endpoint (A : Row t) (B r e h : ℕ) : ℚ≥0 :=
  (r.factorial:ℚ≥0) * (h-r).factorial / 2^(11*h) * component A B r e h

theorem endSum (A : Row t) (B : ℕ) (hi : n ≤ 28) (u : Finset (Fin n)) (e : ℕ) :
    ∑ s ∈ eligible u, endpoint A B u.card e s.card ≤ nodeCost A n B u.card e := by
  apply NNRat.cast_le (K:=ℚ) |>.mp
  unfold nodeCost endpoint
  push_cast
  simpa only [fixedCost] using sumNames u hi (component A B u.card e)

/-- A comparison for each fixed pair of owner sets. The powers keep
the same pair at both endpoints and include rounding of the role prices. -/
def FixedSets (A : Row t) (k : Fin 3) (n B : ℕ) : Prop :=
  ∀ u : Finset (Fin n), u.card ≠ 1 → ∀ s ∈ eligible u,
    let r := u.card
    let x := assigned A.roots k B (t+11) u s
    let p := fun e => endpoint A B r e s.card
    let l := lowerNode r
    let b := upperNode r
    let w := 8*(r-1)-r*l
    let m := r*(b-l)
    if r = 0 then x ≤ p 4 else x^m ≤ p l^(m-w) * p b^w

theorem rolesFromSets (A : Row t) (k : Fin 3) (B : ℕ) (hi : n ≤ 28)
    (fixed : FixedSets A k n B) : RoleBound A k n B := by
  intro u ne
  have small : u.card ≤ n := by simpa using card_le_univ u
  rw [decompose A B hi small]
  have eq : roleSum A.roots k B (t+11) u =
      ((∑ s ∈ eligible u, assigned A.roots k B (t+11) u s : ℚ≥0):ℚ) := by
    unfold roleSum eligible
    push_cast
    rw [sum_filter,sum_filter]
    refine sum_congr rfl fun s _ => ?_
    by_cases m : u ∈ marksFor s <;> simp [m,assigned]
  rw [eq]
  apply NNRat.cast_le.mpr
  by_cases zero : u.card = 0
  · rw [chord,if_pos zero]
    refine le_trans (sum_le_sum ?_) (endSum A B hi u 4)
    intro s hs
    simpa only [if_pos zero] using fixed u ne s hs
  refine suffixChord (eligible u) A.roots (by omega : 2 ≤ u.card)
    _ (fun e s => endpoint A B u.card e s.card) _ (endSum A B hi u) ?_
  intro s hs
  simpa only [if_neg zero] using fixed u ne s hs

#print axioms rolesFromSets
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
