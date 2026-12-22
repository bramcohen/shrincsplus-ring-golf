import Uniform2754OrderedGapBandFinish
import Uniform2754OrderedGapLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


namespace Band

def readout (b : Band) (n u a m : ℕ) (w : Paired.Window) (i : Bool)
    (c : ℕ) (V : Tier → ℚ) :=
  if c < 2 then
    ∑ j ∈ range 2, ∑ d ∈ range (b.size+m-1), Directed.bill
      (Oriented.digit (b.earlyWord n u a m w i j) 256 (d+c*(b.size+m-1))) *
      V (digitTier n c w b.first b.tag j d)
  else
    ∑ r ∈ range m, Directed.bill (Oriented.digit
      (b.forwardWord n u a m w i) 256 (Book.last w.k r c)) *
      V (upperTier n c w (w.k+r))

variable {b : Band} {P : Policy} {V : Tier → ℚ} {a' : Fin 11} {c : ℕ}

theorem Valid.read (h : b.Valid n u a'.val m P w i) (hc : c < 4)
    (nn : ∀ t, 0 ≤ V t) (F : Prices) (D : ℕ → ℚ) :
    b.input w i (finish n u a' c P V) D ≤
    b.readout n u a'.val m w i c V + b.tailCost n u a'.val m w F (growFrom n c V 0) := by
  unfold readout
  split
  · exact h.early (by assumption) nn
  exact h.late (by omega) nn

end Band

variable {P : Policy} {V : Tier → ℚ} {a' : Fin 11} {c : ℕ}

def billed (S : Finset ℕ) (B : ℕ → Team) (side : Team → Band) (n u a c : ℕ) (V : Tier → ℚ) :=
  ∑ j ∈ S, (side (B j)).readout n u a (B j).cutoff (B j).row (B j).seen c V

theorem billed_bound (S : Finset ℕ) (B : ℕ → Team) (side : Team → Band)
    (hu : Width u) (hn : n ≤ 73) (hc : c < 4) (nn : ∀ t, 0 ≤ V t)
    (ready : feasible S B side n)
    (valid : ∀ j ∈ S, (side (B j)).Valid n u a'.val (B j).cutoff P (B j).row (B j).seen)
    (D : ℕ → ℚ) :
    (∑ j ∈ S, (side (B j)).input (B j).row (B j).seen (finish n u a' c P V) D) ≤
      billed S B side n u a'.val c V +
      chargeBins n 226 (delayedBins S B side n u a'.val) (growFrom n c V 0) := by
  let F := finish n u a' c P V
  refine le_trans (sum_le_sum fun j hj => (valid j hj).read hc nn F D) ?_
  rw [sum_add_distrib]
  exact add_le_add le_rfl (delayed_bins S B side hu a'.isLt hn ready F _
    (by intro r; rw [growFrom]; exact nn _))

#print axioms billed_bound

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
