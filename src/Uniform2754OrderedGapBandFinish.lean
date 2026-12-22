import Uniform2754OrderedGapBand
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

def earlyWord (b : Band) (n u a m : ℕ) (w : Paired.Window) (i : Bool) (j : ℕ) :=
  Replay.finish b.size m (b.dataWord n u a m w)
    (fun p => Replay.pairRow b.size m p (Book.early u a w.k (fresh w) i j))

variable {b : Band} {P : Policy} {V : Tier → ℚ} {a' : Fin 11} {c : ℕ}

theorem Valid.early (h : b.Valid n u a'.val m P w i) (hc : c < 2)
    (nn : ∀ t, 0 ≤ V t) :
    (∑ z ∈ range b.size, Directed.state (stateDigit b.packed z) *
      finish n u a' c P V i (b.atZ w z)) ≤
    (∑ j ∈ range 2, ∑ d ∈ range (b.size+m-1), Directed.bill
      (Oriented.digit (b.earlyWord n u a'.val m w i j) 256 (d+c*(b.size+m-1))) *
      V (digitTier n c w b.first b.tag j d)) +
    ∑ z ∈ range b.size, Directed.state (stateDigit b.packed z) *
      remainder n u a'.val (b.atZ w z) m (growFrom n c V 0) := by
  simp only [earlyWord,dataWord,packed_receipt]
  exact invoice_early hc h.width h.plan (fun j _ => h.same j) nn
    (fun _ _ => ⟨rfl,rfl⟩) h.bound
    (fun _ _ _ _ => head_rate h.width h.block _ _ _)
    (Capacity.within u a' w.k m i h.degrees) h.fresh_le

theorem Valid.late (h : b.Valid n u a'.val m P w i) (hc : c=2 ∨ c=3)
    (nn : ∀ t, 0 ≤ V t) :
    (∑ z ∈ range b.size, Directed.state (stateDigit b.packed z) *
      finish n u a' c P V i (b.atZ w z)) ≤
    (∑ r ∈ range m, Directed.bill (Oriented.digit
      (b.forwardWord n u a'.val m w i) 256 (Book.last w.k r c)) *
      V (upperTier n c w (w.k+r))) +
    ∑ z ∈ range b.size, Directed.state (stateDigit b.packed z) *
      remainder n u a'.val (b.atZ w z) m (growFrom n c V 0) := by
  simp only [forwardWord,dataWord,packed_invoice,Replay.digit_limb]
  exact invoice_late hc h.width h.plan (fun j _ => h.same j) nn h.bound
    (fun _ _ _ _ => head_rate h.width h.block _ _ _)
    (Capacity.within u a' w.k m i h.degrees) h.fresh_le

#print axioms Valid.early
#print axioms Valid.late
end Band

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
