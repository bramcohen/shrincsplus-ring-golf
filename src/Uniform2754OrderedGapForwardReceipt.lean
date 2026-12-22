import Uniform2754OrderedGapForwardBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}

variable {P : Policy} {V : Tier → ℚ} {b : Fin 11} {c : ℕ}

theorem invoice_early (hc : c < 2) (hu : Width u)
    (h : ∀ z < s, P b.val i (W z) = some m)
    (same : ∀ z < s, forget (W z) = w) (nn : ∀ t, 0 ≤ V t)
    {first tz : ℕ} (band : ∀ z < s, (W z).z = first+z ∧ (W z).tz=tz)
    (fit : Bounded s m (fun p z => v z * A z p))
    (top : ∀ z < s, ∀ p < m, headPart n u b.val (W z) p ≤ Directed.head p (A z p))
    (hw : Within u b.val w.k i m) (hy : fresh w ≤ 128) :
    (∑ z ∈ range s, Directed.state (v z) * finish n u b c P V i (W z)) ≤
    (∑ j ∈ range 2, ∑ d ∈ range (s+m-1), Directed.bill
      (receipt s m c v A (Book.early u b.val w.k (fresh w) i j) d) *
      V (digitTier n c w first tz j d)) +
    ∑ z ∈ range s, Directed.state (v z) * remainder n u b.val (W z) m (growFrom n c V 0) := by
  exact paid_early hc hu h same nn band fit top
    (H:=Book.early u b.val w.k (fresh w) i)
    (fun _ _ _ hj _ hp _ ht => short_size hy hw hj hp ht)
    (fun _ _ _ _ _ _ => short_early hu hc)

theorem invoice_late (hc : c=2 ∨ c=3) (hu : Width u)
    (h : ∀ z < s, P b.val i (W z) = some m)
    (same : ∀ z < s, forget (W z) = w) (nn : ∀ t, 0 ≤ V t)
    (fit : Bounded s m (fun p z => v z * A z p))
    (top : ∀ z < s, ∀ p < m, headPart n u b.val (W z) p ≤ Directed.head p (A z p))
    (hw : Within u b.val w.k i m) (hy : fresh w ≤ 128) :
    (∑ z ∈ range s, Directed.state (v z) * finish n u b c P V i (W z)) ≤
    (∑ r ∈ range m, Directed.bill (_root_.Uniform2754.Small.Packed.limb
      _root_.Uniform2754.Small.Packed.Columns.base (invoice u b.val s m i w v A)
      (Book.last w.k r c)) * V (upperTier n c w (w.k+r))) +
    ∑ z ∈ range s, Directed.state (v z) * remainder n u b.val (W z) m (growFrom n c V 0) := by
  exact paid_late (by omega) hu h same nn fit top
    (K:=Book.item u b.val w.k (fresh w) i m) (N:=Book.offset w.k m)
    (idx:=fun r => Book.last w.k r c)
    (fun _ hp _ hj => item_size hy hw hp hj)
    (fun r hr => (Book.last_range w.k m r c hr hc).1)
    (fun _ hr _ _ => short_last hu hr hc)
#print axioms invoice_early
#print axioms invoice_late
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
