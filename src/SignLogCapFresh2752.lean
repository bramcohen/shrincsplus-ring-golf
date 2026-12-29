import SignLogCapResumed2752

/-! See docs/reduction/SignLogCapFresh2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (Span field draw other)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {z : Site} {s t : MachineState} {ps : List Word} {d : Word}
    {y : RowLabel} {xs : List RowLabel} {b : Bool}

def firstHead (s : MachineState) :=
  Append.pointer s (other s + 8) + (Append.pointer s (source s + 24) <<< (2 : Nat))

structure Fresh (z : Site) (s : MachineState) (b : Bool) (y : RowLabel)
    (ps : List Word) (d : Word) (xs : List RowLabel) : Prop where
  pc : s.pc = TopSeek.loc z.seek 18
  row : RootRow (raised s) b y
  zone : Zone z (raised s)
  drawn : s.getReg .x4 = draw (raised s)
  opposite : s.getReg .x4 ^^^ 64 = other (raised s)
  zero : Scan.saved (raised s) = 0
  data : Contents (raised s) (firstHead (raised s)) ps d xs
  bounds : ∀ q ∈ ps, (Scan.cur (raised s)).toNat < q.toNat ∧ q.toNat + 32 ≤ 2^32

theorem Fresh.scan (a : Fresh z s b y ps d xs) (h : Hash) :
    ∃ t, Prefix image h z.cut s t 15 ∧ Reload (raised s) t ∧
      AtScan z t b y ps d xs ∧ t.getReg .x20 = source t := by
  obtain ⟨v,path,pc,get⟩ := fresh h a.pc (by rw [a.drawn]; exact a.row.child)
    a.row.span (by rw [a.opposite]; exact a.row.partner) a.row.lazy a.drawn a.opposite
  have row := a.row.move get.same
  have addr : v.getReg .x20 = source (raised s) := get.current
  have cur : Scan.cur (z.enter v) = Scan.cur (raised s) := congrArg (· + 28) get.node
  have mem : (z.enter v).mem = (raised s).mem := get.mem
  have saved : Scan.saved (z.enter v) = 0 := by
    rw [← a.zero]
    unfold Scan.saved Append.pointer
    rw [cur]
    simp only [WordMem.getWord32_eq,MachineState.getMem,mem]
  have opp : (z.enter v).getReg .x8 = other (raised s) := get.opposite
  have ptr : (z.enter v).getReg .x20 = source (raised s) := addr
  have first : Scan.selected (z.enter v) = firstHead (raised s) := by
    rw [Scan.selected,if_pos saved]
    simp only [Scan.firstSlot,Scan.label,opp,ptr,firstHead,Append.pointer,
      WordMem.getWord32_eq,MachineState.getMem,mem]
  have ready : Scan.Ready (z.enter v) := by
    refine ⟨rfl,?_,row.root,?_,fun _ => ?_⟩
    · rw [ptr]; exact a.row.valid
    · rw [cur]; exact a.row.span.load 28 (by decide) (by decide)
    · rw [opp]; exact a.row.partner.load 8 (by decide) (by decide)
  have current : v.getReg .x20 = source v := addr.trans get.same.address.symm
  have loaded : Loaded z v b y ps d xs := by
    refine ⟨pc,layout_of_bounds ready ?_,?_,?_,?_,?_⟩
    · rw [cur]; exact a.bounds
    · rw [first]; exact contents_mem a.data mem
    · rw [current]; exact row.record
    · rw [current]; exact row.apart
    · rw [get.bit]; exact a.row.sideEq
  refine ⟨v,path,get,⟨get.index.trans get.same.bit.symm,row,a.zone.move get.same,
    loaded,?_⟩,current⟩
  rw [show Scan.cur v = Scan.cur (raised s) from cur]
  exact a.bounds

end Alias29.U2752.LogHeads.Bucket.Site
