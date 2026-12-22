import Uniform2754OrderedGapCeiling
import Uniform2754OrderedGapRoutedStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


structure Band where
  size : ℕ
  first : ℕ
  tag : ℕ
  packed : ℕ

namespace Band

variable (b : Band)

def atZ (w : Paired.Window) (j : ℕ) : Paired.Window :=
  {w with z := b.first+j, tz := b.tag}

def input (w : Paired.Window) (i : Bool) :=
  incoming (range b.size) (fun j => Directed.state (stateDigit b.packed j)) (b.atZ w) i

def tailCost (n u a m : ℕ) (w : Paired.Window) : Bill := fun _ D =>
  ∑ j ∈ range b.size, Directed.state (stateDigit b.packed j) * remainder n u a (b.atZ w j) m D

def heads (n u a : ℕ) (w : Paired.Window) (j : ℕ) :=
  headRate n u a (b.atZ w j)

def dataWord (n u a m : ℕ) (w : Paired.Window) :=
  Replay.stateWord b.size b.packed (fun j => Replay.headRow b.size m j (b.heads n u a w j))

def forwardWord (n u a m : ℕ) (w : Paired.Window) (i : Bool) :=
  Replay.send b.size m (b.dataWord n u a m w)
    (fun p => Replay.pack 256 (Book.item u a w.k (fresh w) i m p) (Book.offset w.k m))

structure Valid (n u a m : ℕ) (P : Policy) (w : Paired.Window) (i : Bool) : Prop where
  width : Width u
  block : a < 11
  length : n ≤ 73
  states : b.size ≤ 25
  recent : b.first+b.size ≤ n+1
  clean : forget w = w
  fresh_le : fresh w ≤ 128
  degrees : w.k+m ≤ 25
  pop : w.k+m ≤ n+1
  plan : ∀ j < b.size, P a i (b.atZ w j) = some m

variable {b} {P : Policy}

theorem Valid.same (h : b.Valid n u a m P w i) (j : ℕ) :
    forget (b.atZ w j) = w := h.clean

theorem Valid.bound (h : b.Valid n u a m P w i) :
    Bounded b.size m (fun p j => stateDigit b.packed j * b.heads n u a w j p) := by
  apply state_fit h.states h.degrees
  intro j hj p _
  have e := h.recent
  exact head_size h.width h.block h.length _ (show b.first+j ≤ n by omega) _

theorem Valid.pending (h : b.Valid n u a m P w i) :
    Pending n u a m P w (b.forwardWord n u a m w i) (b.input w i) (b.tailCost n u a m w) := by
  rw [forwardWord,dataWord,packed_invoice]
  exact pending_invoice h.width h.block (fun j _ => h.same j)
    (fun j hj => h.plan j (mem_range.mp hj)) h.bound
    (fun _ _ _ _ => head_rate h.width h.block _ _ _) h.fresh_le h.degrees h.pop

#print axioms Valid.pending
end Band

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
