import SiblingMask
namespace Short2755.Primary.Trio.Track.Both
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable (i : Fin 31) (x : Phys) (hx : border x) (v : Helpers i)
def polynomial (g : ℕ → ℚ) :=
  (∏ j, rolled x (v j) 42) *
    totalCost univ (fun j => bern (2 * occupancyRate (timeLeft x hx (v j)))) g

def actual (R : Matrix (load i)) (B : Helpers i) :=
  if inside x v B then fullScore i FullGuard.keep x B R else 0

structure Envelope (g : Matrix (load i) → ℕ → ℚ) : Prop where
  nn : ∀ R n, 0 ≤ g R n
  inc : ∀ R, Monotone (g R)
  cover : ∀ R B, inside x v B →
    ∃ z : ℚ, ∃ l : List Knot, 0 ≤ z ∧ joined i B R x ≤ z * (l.map Knot.val).prod ∧
      ∀ n ≤ load i, coin n (highPair z l) ≤ g R n

theorem charge (hi : layer i = 0) (small : load i ≤ 18)
    {g : Matrix (load i) → ℕ → ℚ} (h : Envelope i x v g) :
    umean (Helpers i) (fun B => umean (Matrix (load i)) (fun R => actual i x v R B)) ≤
    umean (Matrix (load i)) (fun R => polynomial i x hx v (g R)) := by
  rw [←commute (actual i x v)]
  apply umean_mono
  intro R
  apply le_trans _ (bothPaid i x hi hx v (g R) (h.nn R) (h.inc R))
  apply umean_mono
  intro B
  unfold actual
  split
  next a =>
    obtain ⟨z,l,hz,hb,up⟩ := h.cover R B a
    have m : (contacts i x B).card ≤ load i := by
      simpa using (contacts i x B).card_le_univ
    exact coveredCoin i small x B R z l _ _ hz hb le_rfl
      (fun n hn => (up n (hn.trans m)).trans (h.inc R hn))
  next => exact le_rfl

#print axioms charge
end
end Short2755.Primary.Trio.Track.Both
