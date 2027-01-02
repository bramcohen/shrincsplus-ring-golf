import SignOwnerThirdDraw

/-! The earlier miss supplies the sole partner on the revisit. The
third menu may mark its old record as a twin. When its draw matches
the partner that write is impossible, since the old labels differ. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores
open Owner (Height Target)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {h : Height} {s t u : MachineState} {x : Word} {k f z len o : Nat}

variable {A : Word → Prop} {old d v w y : MachineState} {p : Place} {n b : Nat} {q : Hash}
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

/-- A label together with the two root words that produced it. -/
structure MenuRecord (s : MachineState) (ptr : Word) (a : BitVec 256) : Prop where
  low : s.getMem ptr = Cached.low a
  high : s.getMem (ptr+8) = Cached.high a
  key : label s ptr = Cached.low a &&& 255#64

private theorem MenuRecord.keep {a : BitVec 256} (r : MenuRecord s x a)
    (lo : t.getMem x = s.getMem x) (hi : t.getMem (x+8) = s.getMem (x+8))
    (key : t.getMem (x+24) = s.getMem (x+24)) : MenuRecord t x a := by
  refine ⟨lo.trans r.low,hi.trans r.high,?_⟩
  rw [label,TopSeek.word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,key]
  exact r.key

def OwnerOne (h : Height) (q : Hash) (s : MachineState) :=
  ∃ y k r, OwnerMenu.Result q y k r h.tip h.secondFrame h.secondList 0 ∧
    MenuRecord s h.rightRecord (OwnerMenu.reply q y k h.secondFrame h.secondList 0)

structure Revisited (h : Height) (q : Hash) (s : MachineState) : Prop where
  data : Owner.ParentData h s
  start : TopSeek.first s h.secondPtr = h.rightRecord
  old : label s h.leftRecord = s.getMem h.leftRecord &&& 255#64
  diff : label s h.leftRecord ≠ label s h.rightRecord
  right : OwnerOne h q s

private theorem revisitTarget (target : Target h x k f z len o) (again : o = 0) :
    x = atByte h.firstFrame ∧ f = h.firstFrame ∧ z = h.firstList ∧ len = 1 := by
  cases target
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · contradiction

theorem AfterPair.revisit (r : AfterPair A old d p n b q s v t)
    (visit : NextVisit (height p) t w k f z len o) (again : o = 0) :
    Revisited (height p) q w := by
  have ptr := (revisitTarget visit.target again).1
  obtain ⟨m,pair,draw⟩ := r.previous
  rcases draw.choice with ⟨pc,_,_,_,mem⟩|⟨_,_,other,_⟩
  · rcases pair.outcome with ⟨comp,miss⟩|⟨_,_,_,_,_,_,joined⟩
    · obtain ⟨a,second,_,cmp,_⟩ := comp.trace
      obtain ⟨b,y,i,first,_,_,right,back⟩ := second.trace
      obtain ⟨l,j,_,_,_,left⟩ := first.trace
      have copy : w.mem = m.mem := visit.mem.trans mem
      have keep (x : Word) (hx : x ≠ (height p).parentPtr+24) : w.getMem x = a.getMem x :=
        (congrFun copy _).trans (cmp.mem x hx)
      have start : TopSeek.first a (height p).secondPtr = (height p).rightRecord := by
        apply BitVec.eq_of_toNat_eq
        rw [first_eq,Owner.Height.secondPtr,Owner.word_read (height p).rightSpan.1,Nat.add_zero,back.second,
          Owner.Height.rightRecord,atByte,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by cases height p <;> decide)]
      refine ⟨second.parentData.keep (fun x hx => keep x hx.2.2),?_,?_,?_,y,i,a,right,?_⟩
      · rw [TopSeek.first,keep _ (by cases height p <;> decide)]
        exact start
      · have eq : label b (height p).leftRecord =
            Cached.low (OwnerMenu.reply q l j (height p).firstFrame (height p).firstList 0) &&& 255#64 := by
          apply BitVec.eq_of_toNat_eq
          exact (Owner.word_read (height p).leftRecordSpan.1 b 24).trans left.label
        rw [label,TopSeek.word,keep _ (by cases height p <;> decide),
          back.left _ (by cases height p <;> decide) (by cases height p <;> decide),
          keep _ (by cases height p <;> decide),
          back.left _ (by cases height p <;> decide) (by cases height p <;> decide)]
        exact eq.trans (congrArg (· &&& 255#64) left.root.first.symm)
      · rw [label,label,TopSeek.word,TopSeek.word,MachineState.getMem,MachineState.getMem,copy]
        exact miss.diff
      · refine ⟨(keep _ (by cases height p <;> decide)).trans right.root.first,
          (keep _ (by cases height p <;> decide)).trans right.root.second,?_⟩
        rw [label,TopSeek.word,keep _ (by cases height p <;> decide)]
        apply BitVec.eq_of_toNat_eq
        exact (Owner.word_read (height p).rightRecordSpan.1 a 24).trans right.label
    · exact False.elim ((show (height p).seek ≠ loc (height p).seek 18 by
        cases height p <;> decide) (pc.symm.trans joined.pc))
  · exact False.elim ((show (height p).parentPtr+64 ≠ atByte (height p).firstFrame by
      cases height p <;> decide) (other.symm.trans ptr))

structure ThirdPair (h : Height) (q : Hash) (t : MachineState) : Prop where
  data : Owner.ParentData h t
  start : TopSeek.first t h.secondPtr = h.rightRecord
  left : ∃ s u, OwnerMenu.Result q s u t h.tip h.firstFrame h.firstList 1 ∧
    MenuRecord t (thirdRecord h) (OwnerMenu.reply q s u h.firstFrame h.firstList 1)
  right : OwnerOne h q t
  clean : label t (thirdRecord h) = label t h.rightRecord → t.getReg .x26 = 0

private theorem revisitRecord (out : OwnerMenu.Result q s u t h.tip h.firstFrame h.firstList 1) :
    MenuRecord t (thirdRecord h) (OwnerMenu.reply q s u h.firstFrame h.firstList 1) := by
  have ptr : thirdRecord h = atByte (h.firstList + 32*1) := by cases h <;> rfl
  rw [ptr]
  refine ⟨out.root.first,out.root.second,?_⟩
  apply BitVec.eq_of_toNat_eq
  exact (Owner.word_read (f := h.firstList + 32*1) (by cases h <;> decide) t 24).trans out.label

private theorem Revisited.clean (r : Revisited h q s)
    (out : OwnerMenu.Result q s u t h.tip h.firstFrame h.firstList 1)
    (zero : s.getReg .x26 = 0)
    (peer : label t h.rightRecord = label s h.rightRecord)
    (same : label t (thirdRecord h) = label t h.rightRecord) : t.getReg .x26 = 0 := by
  rw [out.twins]
  cases eq : (OwnerMenu.plan q s u h.firstFrame h.firstList 1).found with
  | none => exact zero
  | some i =>
    obtain ⟨lo,hi,_,old,_⟩ := OwnerTip.search_found eq
    have atStart : i = h.firstList := by omega
    subst i
    exact False.elim (r.diff (r.old.trans ((congrArg (· &&& 255#64) old).trans
      ((revisitRecord out).key.symm.trans (same.trans peer)))))

theorem Revisited.returned (r : Revisited h q s) (target : Target h x k f z len o)
    (again : o = 0) (zero : s.getReg .x26 = 0)
    (entry : OwnerMenu.Entry s h.tip f z len) (out : OwnerMenu.Result q s u t h.tip f z len) :
    ThirdPair h q t := by
  obtain ⟨_,rfl,rfl,rfl⟩ := revisitTarget target again
  have keep (a : Word) (range : 0x101000 ≤ a.toNat ∧ a.toNat ≠ h.firstFrame ∧
      (a.toNat < h.firstList ∨ h.firstList+64 ≤ a.toNat)) : t.getMem a = s.getMem a := by
    refine out.frame a (entry.outside a (by omega)) range.2.1 (by omega) ?_
    intro i found
    obtain ⟨lo,hi,_⟩ := OwnerTip.search_found found
    omega
  have keepKey : t.getMem (h.rightRecord+24) = s.getMem (h.rightRecord+24) :=
    keep _ (by cases h <;> decide)
  obtain ⟨y,j,b,call,record⟩ := r.right
  refine ⟨r.data.keep ?_,?_,⟨s,u,out,revisitRecord out⟩,
    ⟨y,j,b,call,record.keep (keep _ (by cases h <;> decide))
      (keep _ (by cases h <;> decide)) keepKey⟩,r.clean out zero ?_⟩
  · rintro a ⟨lo,hi,_⟩
    have := entry.apart
    exact keep a (by omega)
  · rw [TopSeek.first,keep _ (by cases h <;> decide)]
    exact r.start
  · rw [label,TopSeek.word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,keepKey]
    rfl

end Alias29.U2752.Signer.Scan.Attached.Route
