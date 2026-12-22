import Uniform2754ChainLateProofSatTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset
noncomputable section
set_option maxHeartbeats 2400000

abbrev Channels := ℕ → ℕ → ℕ → Bool → Gain

/-- Lookup need only agree at the counts actually used by the degree. -/
def Channels.Valid (R : Channels) (A : Deck) (k d : ℕ) (i : Bool) :=
  ∀ e ≤ d, ∀ o a s, a < 3 → s ≤ k+d →
    R k e (d-e) i o a s = atCell A 28 k e (d-e) i o a s

def Channels.row (R : Channels) (k : ℕ) (i : Bool) (d e : ℕ) :=
  lane (k+d+1) (R k e (d-e) i)

theorem Channels.row_eq {R : Channels} {A : Deck} {k d : ℕ} {i : Bool}
    (h : R.Valid A k d i) (e : ℕ) (he : e ≤ d) (q : ℕ) :
    lane (k+d+1) (atCell A 28 k e (d-e) i) q = R.row k i d e q := by
  have hs : q % (k+d+1) ≤ k+d := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  unfold row lane
  dsimp only
  simp only [h e he _ 0 _ (by decide) hs,h e he _ 1 _ (by decide) hs,
    h e he _ 2 _ (by decide) hs]

def Page.Small (V : Page) :=
  (∀ i age w, V.fine i age w ≤ 2^288) ∧ (∀ i k, V.pool i k ≤ 2^288)

theorem successorSmall {V : Page} (h : V.Small) (k d : ℕ) (seeds : ℕ → Seed) (g q : ℕ) :
    successors k d V seeds g q ≤ 2^288 := by
  unfold successors entry Seed.gain
  split
  · exact h.2 _ _
  exact h.1 _ _ _

def Channels.table (R : Channels) (k : ℕ) (i : Bool) (bits : ℕ)
    (groups : ℕ → ℕ) (seeds : ℕ → ℕ → Seed) : Table :=
  ⟨bits,groups,seeds,R.row k i⟩

theorem Channels.check {R : Channels} {A : Deck} {k top bits : ℕ} {i : Bool} {V : Page}
    (groups : ℕ → ℕ) (seeds : ℕ → ℕ → Seed)
    (ok : ∀ d ≤ top, R.Valid A k d i) (small : V.Small)
    (room : ∀ d ≤ top, 2^288 * (∑ e : Fin (d+1), ∑ q : Fin (4*(k+d+1)),
      R.row k i d e.val q.val) < 2^bits) :
    (R.table k i bits groups seeds).Checked A k top i V :=
  ⟨fun d hd e he q _ => row_eq (ok d hd) e he q,
   fun d _ g _ q _ => successorSmall small k d (seeds d) g q,room⟩

#print axioms Channels.check
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
