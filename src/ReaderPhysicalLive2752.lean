import ReaderPhysicalRank2752
import Uniform2752NonceSlotRanks

/-! ReaderPhysicalRank2752.md. Read both links before assigning a half rank. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open MenuRisk (Width)
open _root_.Alias29.U2752.Signer.Scan.Stores.Owner (Height)
open _root_.Alias29.U2752.Signer.Scan.Reveal.Opening (Row)
open _root_.Alias29.U2752.Signer.MenuChain (load)

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
  (Fill History Slot quarterSlot halfSlot addrOf quarterFill halfFill)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

structure Snapshot (p : P) where
  height : Height
  size : (width p).owners = height.count
  before : MachineState
  after : MachineState
  header : BitVec 64
  kept : Finset (Slot height)

namespace Snapshot
variable {p : P} (r : Snapshot p) {q : Hash} {zeros : Zeros p}

def owner (o : Owner p) : Fin r.height.count := ⟨o.val,r.size ▸ o.isLt⟩

def quarter (o : Owner p) {t : Fin 6} (h : 2 ≤ t.val) (i : Rank p t) : Slot r.height :=
  quarterSlot (r.owner o) ⟨(t.val-2)/2,by omega⟩ ⟨(t.val-2)%2,by omega⟩ (cell o h i).2

def linked (o : Owner p) {t : Fin 6} (h : t.val < 2) (i : Rank p t)
    (ptr : BitVec 64) : Prop :=
  (∃ k : Fin 25, halfSlot (r.owner o) ⟨t.val,h⟩ k ∈ r.kept ∧
    ptr = addrOf (halfSlot (r.owner o) ⟨t.val,h⟩ k)) ∧
  ∀ b : Bool,
    let u := Width.child t h b
    let j : Rank p u := ⟨Width.coord i.val b,Width.fits _ _ h i b⟩
    let slot := r.quarter o (t := u) (by simp only [u,Width.child]; omega) j
    slot ∈ r.kept ∧ Row.quarter.child r.after ptr b = addrOf slot

def present (o : Owner p) (t : Fin 6) (i : Rank p t) : Prop :=
  if h : t.val < 2 then ∃ ptr, r.linked o h i ptr
  else r.quarter o (Nat.le_of_not_lt h) i ∈ r.kept

def readFill (o : Owner p) (t : Fin 6) (i : Rank p t) : Fill :=
  if h : t.val < 2 then
    let ptr := if e : ∃ ptr, r.linked o h i ptr then e.choose else 0
    halfFill r.after r.header o.val ⟨t.val,h⟩ ptr
  else quarterAtRank r.before r.header o (Nat.le_of_not_lt h) i

def Operands (zeros : Zeros p) : Prop :=
  ∀ (o : Owner p) (t : Fin 6) (h : 2 ≤ t.val) (i : Rank p t),
    let f := quarterAtRank r.before r.header o h i
    f.right.hi.toNat < 2 ∧ projectTriple f.left = (zeros (cell o h i).1).1 ∧
      projectTriple f.right = (zeros (cell o h i).1).2

theorem readQuarter (tag : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header p r.header)
    (hist : History q p r.before r.kept r.after)
    (o : Owner p) {t : Fin 6} (h : 2 ≤ t.val) (i : Rank p t)
    (mem : r.quarter o h i ∈ r.kept) :
    load r.after (addrOf (r.quarter o h i)) =
      (quarterAtRank r.before r.header o h i).node q 0 := by
  unfold quarter at mem
  exact (hist.quarterStored tag mem).1

theorem readRank (tag : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header p r.header)
    (hist : History q p r.before r.kept r.after) (ops : r.Operands zeros)
    (o : Owner p) (t : Fin 6) (i : Rank p t) (mem : r.present o t i) :
    AtRank q zeros o t i (r.readFill o t i) := by
  have atQ (u : Fin 6) (hu : 2 ≤ u.val) (j : Rank p u) :
      QuarterAt zeros (cell o hu j) (quarterAtRank r.before r.header o hu j) := by
    obtain ⟨small,lft,rgt⟩ := ops o u hu j
    have e := quarterRank (a := r.before) (q := q) (o := o) (i := j) (zeros := zeros) hu tag small lft rgt
    rw [AtRank,dif_neg (Nat.not_lt.mpr hu)] at e
    exact e
  by_cases h : t.val < 2
  · rw [present,dif_pos h] at mem
    simp only [readFill,dif_pos h,dif_pos mem]
    let u (b : Bool) := Width.child t h b
    have hu (b : Bool) : 2 ≤ (u b).val := by simp only [u,Width.child]; omega
    let j (b : Bool) : Rank p (u b) := ⟨Width.coord i.val b,Width.fits _ _ h i b⟩
    let f (b : Bool) := quarterAtRank r.before r.header o (hu b) (j b)
    have endpoints (b : Bool) :
        load r.after (Row.quarter.child r.after mem.choose b) = (f b).node q 0 := by
      obtain ⟨live,eq⟩ := mem.choose_spec.2 b
      rw [eq]
      exact r.readQuarter tag hist o (hu b) (j b) live
    exact halfRank (child := f) (s := r.after) (ptr := mem.choose) (o := o) (i := i) h tag (fun b => atQ (u b) (hu b) (j b))
      (endpoints false) (endpoints true)
  · rw [readFill,dif_neg h,AtRank,dif_neg h]
    exact atQ t (Nat.le_of_not_lt h) i

def block (success : Prop) (pick : (o : Owner p) → (t : Fin 6) → Option (Rank p t)) :
    Block p where
  success := success
  live o t := Finset.univ.filter (r.present o t)
  fill := r.readFill
  chosen := pick

theorem filled (tag : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Header p r.header)
    (hist : History q p r.before r.kept r.after) (ops : r.Operands zeros)
    {blocks : ∀ z, Block z} (u : Block.Requests q blocks)
    {ok : Prop} {pick : (o : Owner p) → (t : Fin 6) → Option (Rank p t)}
    (eq : blocks p = r.block ok pick) :
    FilledSlots q zeros (Block.cache q blocks u) := by
  intro s hp _
  rcases Block.labels_at q blocks u s hp with nil | ⟨o,t,d,vals⟩
  · exact Or.inl nil
  rw [eq] at vals
  refine Or.inr ⟨o,t,d,(r.block ok pick).live o t,r.readFill o t,vals,?_⟩
  intro i hi
  exact r.readRank tag hist ops o t i (Finset.mem_filter.mp hi).2

#print axioms readQuarter
#print axioms readRank
#print axioms filled
end Snapshot
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
