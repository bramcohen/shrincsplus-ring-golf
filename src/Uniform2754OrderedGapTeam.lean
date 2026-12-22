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


structure Team where
  row : Paired.Window
  seen : Bool
  cutoff : ℕ
  left : Band
  right : Band
  mask : ℕ

namespace Team

variable (b : Team)

def input : Bill := fun F D =>
  b.left.input b.row b.seen F D + b.right.input b.row b.seen F D

def total (n u a : ℕ) :=
  b.left.forwardWord n u a b.cutoff b.row b.seen +
  b.right.forwardWord n u a b.cutoff b.row b.seen

def sent (n u a : ℕ) :=
  b.total n u a &&& reserveMask (Book.offset b.row.k b.cutoff) b.mask

def deferred (n u a : ℕ) : Bill := fun F D =>
  lost n b.cutoff (b.total n u a - b.sent n u a) b.row D +
    (b.left.tailCost n u a b.cutoff b.row F D + b.right.tailCost n u a b.cutoff b.row F D)

structure Valid (n u a : ℕ) (P : Policy) : Prop where
  left : b.left.Valid n u a b.cutoff P b.row b.seen
  right : b.right.Valid n u a b.cutoff P b.row b.seen

variable {b} {P : Policy}

theorem Valid.step (h : b.Valid n u a P) :
    Step n u a P b.input (fun F D =>
      delivered n b.cutoff (b.sent n u a) b.row F + b.deferred n u a F D) := by
  have e := h.left.pending.masked h.right.pending
    (reserveMask (Book.offset b.row.k b.cutoff) b.mask) h.left.degrees h.left.pop
  intro F D dn dm cap
  exact (e F D dn dm cap).trans (le_of_eq (add_assoc ..))

theorem sent_fit (b : Team) (n u a r : ℕ) (hr : r < b.cutoff) (d : ℕ)
    (hd : d < rowWidth b.row r) :
    _root_.Uniform2754.Small.Packed.limb _root_.Uniform2754.Small.Packed.Columns.base
      (b.sent n u a) (Book.offset b.row.k r+d) < 2^232 := reserve_fit hr hd

variable {α : Type}

theorem run (S : Finset α) (B : α → Team)
    (T : Finset Paired.Window) (t : Paired.Window → ℕ → ℕ)
    (h : ∀ j ∈ S, (B j).Valid n u a P)
    (routing : Routing n (cells S (fun j => (B j).cutoff)) (fun j => (B j.1).row)
      (fun j => (B j.1).sent n u a) (fun j => j.2) T t) :
    Step n u a P (fun F D => ∑ j ∈ S, (B j).input F D)
      (fun F D => (∑ q ∈ T, arrival q (t q) F) + ∑ j ∈ S, (B j).deferred n u a F D) :=
  routed_step S (fun j => (B j).cutoff) (fun j => (B j).row) (fun j => (B j).sent n u a)
    (fun j => (B j).input) (fun j => (B j).deferred n u a) T t (fun j hj => (h j hj).step) routing

#print axioms run
#print axioms Valid.step
end Team

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
