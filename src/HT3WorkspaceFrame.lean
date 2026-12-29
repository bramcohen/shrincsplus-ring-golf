import HT3LaunchGroupFields2752

/-! The caller's memory outside the packet, the entire HT3 heap and
the split mark bank. In particular this covers the packer's records. -/

namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {h : Hash} {m : Mode} {s t u v x z y : MachineState}
  {i j k n c f : Nat}
  {d l r up base : Word} {a : BitVec 256}

def CallerAddr (q : Word) : Prop :=
  q.toNat < 0x2000 ∨ (0x2060 ≤ q.toNat ∧ q.toNat < 0x80000) ∨ 0xff6000 ≤ q.toNat

def CallerFrame (s t : MachineState) : Prop :=
  ∀ q, CallerAddr q → t.getMem q = s.getMem q

theorem CallerFrame.trans (a : CallerFrame s t) (b : CallerFrame t u) :
    CallerFrame s u := fun q hq => (b q hq).trans (a q hq)

theorem CallerFrame.descend (a : TopSeek.Kept s t) : CallerFrame s t :=
  fun q _ => congrFun a.mem q

variable {q : Word}

theorem CallerAddr.packet (b : CallerAddr q) : q.toNat < 0x2000 ∨ 0x2060 ≤ q.toNat := by
  unfold CallerAddr at b
  omega

theorem CallerAddr.frame (b : CallerAddr q) (hj : j ≤ 824) : q ≠ addr j := by
  rintro rfl
  have e := Frames.addr_nat hj
  unfold CallerAddr at b
  omega

theorem CallerAddr.cursor (b : CallerAddr q) (hj : j ≤ 824) : q ≠ addr j + 24 := by
  rintro rfl
  have e := Frames.addr_nat hj
  unfold CallerAddr at b
  have off : (24 : Word).toNat = 24 := rfl
  rw [BitVec.toNat_add_of_lt (by omega)] at b
  omega

theorem CallerAddr.record (b : CallerAddr q) (slot : Group.slotOK d) :
    q.toNat < d.toNat ∨ d.toNat + 32 ≤ q.toNat := by
  unfold CallerAddr at b
  unfold Group.slotOK at slot
  omega

/-- At a twin hit both label words, old and new, can be changed. The
layout places both above the installed frame and inside the record area. -/
theorem CallerFrame.twins (out : TopTwins.Exit s t n base) (table : TopTwins.Layout s n)
    (node : s.getReg .x4 = addr j) (hj : j ≤ 824)
    (limit : (s.getReg .x8).toNat + 32 ≤ 0x830000) : CallerFrame s t := by
  intro q b
  obtain ⟨u,scan,_,rest⟩ := out.scan
  rw [rest _ (by rw [node]; exact b.frame hj)]
  rcases scan with ⟨_,_,same⟩ | ⟨i,hi,_,_,_,update⟩
  · exact same q
  have lo := table.before
  rw [node,Frames.addr_nat hj] at lo
  have entries := table.entries
  have index := table.slot_bound hi
  have off : (24 : Word).toNat = 24 := rfl
  have sep (p : Word) (low : (s.getReg .x16).toNat ≤ p.toNat)
      (high : p.toNat ≤ (s.getReg .x8).toNat) : q ≠ p + 24 := by
    rintro rfl
    unfold CallerAddr at b
    rw [BitVec.toNat_add_of_lt (by omega)] at b
    omega
  rw [update, if_neg (sep _ (by omega) le_rfl), if_neg (sep _ (by omega) (by omega))]

/-- This also applies when the table is nonempty. The bound is on the
fresh record, with the earlier slots bounded by the executed layout. -/
theorem CallerFrame.inserted (out : Matched.Inserted base s t a n k)
    (node : s.getReg .x4 = addr j) (hj : j ≤ 824)
    (limit : (TopHash.slot s).toNat + 32 ≤ 0x830000) : CallerFrame s t := by
  obtain ⟨u,fresh,done⟩ := out.scan
  obtain ⟨v,parsed,pos,store⟩ := fresh.saved
  refine CallerFrame.trans ?_ (.twins done fresh.layout (fresh.frame.trans node) hj
    (by rw [fresh.record]; exact limit))
  have lo := fresh.layout.before
  have entries := fresh.layout.entries
  rw [fresh.frame,node,Frames.addr_nat hj] at lo
  rw [fresh.record] at entries
  intro q b
  refine (store.mem _ ?_).trans (parsed.mem _ b.packet)
  rw [pos]
  unfold CallerAddr at b
  omega

theorem CallerFrame.step (p : TopSeek.AfterZero (addr j) s t) (hj : j ≤ 824) :
    CallerFrame s t := fun q b => p.keep q (b.cursor hj)

/-- An empty twin scan writes the record and END. -/
theorem EmptyUpdate.callerFrame (e : EmptyUpdate s t d l r a n)
    (node : s.getReg .x4 = addr j) (hj : j ≤ 824) (slot : Group.slotOK d) :
    CallerFrame s t := by
  intro q b
  exact e.keep q (by rw [node]; exact b.frame hj) b.packet (b.record slot)

/-- Lazy return through matching the two children, the cursor change,
the HASH packet and the insertion into an empty table. -/
theorem LazyJoin.callerFrame (a : LazyJoin m h s t u (addr j) up d l r n)
    (hj : j ≤ 824) (slot : Group.slotOK d) : CallerFrame s u :=
  fun q b => a.keep q (b.frame hj) (b.cursor hj) b.packet (b.record slot)

#print axioms CallerFrame.twins
#print axioms CallerFrame.inserted
#print axioms CallerFrame.step
#print axioms EmptyUpdate.callerFrame
#print axioms LazyJoin.callerFrame
end Alias29.U2752.HT3.Launch
