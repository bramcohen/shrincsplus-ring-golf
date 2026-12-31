import HT3LaunchFifth2752

/-! Static address conditions for fresh HT3 nodes. Recover the live
table, ports, parent modulus and empty-tip inputs from the actual heap. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s u : MachineState}
  {seed : BitVec 128} {ra sp d : Word} {w : List Word} {j p : Nat}

def slotOK (d : Word) := 0xb2010 ≤ d.toNat ∧ d.toNat + 32 ≤ 0x830000 ∧ d.toNat % 8 = 0

theorem slot_span (ok : slotOK d) : TopHash.Span d 32 := by
  obtain ⟨lo,hi,al⟩ := ok
  exact ⟨by omega,le_trans hi (by decide),al⟩

def emptyAt (w : List Word) (j : Nat) (d : Word) (p : Nat) : Prop :=
  2 ≤ j ∧ j < 824 ∧ untouched w (addr j + 0) ∧ untouched w (addr j + 16) ∧
  untouched w (addr (j/2) + 8) ∧ ((Frames.lists j).truncate 32).zeroExtend 64 = d ∧
  ((Frames.w (Frames.modulus (j/2))).truncate 32).zeroExtend 64 = divisor p ∧ Fits p ∧ slotOK d

def tipAt (w : List Word) (j : Nat) (d : Word) : Prop :=
  emptyAt w j d 1 ∧ 412 ≤ j ∧ untouched w (addr j + 8) ∧ untouched w (addr j + 40) ∧
  d.ult (((Frames.limit j (Frames.lists j)).truncate 32).zeroExtend 64) = true

theorem frame_bounds (lo : 1 ≤ j) (hi : j < 824) :
    TopHash.Span (addr j) 64 ∧ (addr j).toNat + 64 ≤ 0xb2010 := by
  have e := Frames.addr_nat (j := j) (by omega)
  refine ⟨⟨?_,?_,?_⟩,?_⟩ <;> (try unfold MEMORY_BYTES) <;> omega

theorem table (live : LiveHeap s u w) (r : Loaded m h seed ra sp s) (link : 0xb2000 ∉ w)
    (ok : emptyAt w j d p) : EmptyParent u (addr j) (addr (j/2)) d p := by
  obtain ⟨lo,hi,start,child,md,list,modulus,fit,space⟩ := ok
  obtain ⟨ref,_,_,ports,x,y,heap,mem⟩ := live.installed r link
  have node := frame_bounds (j := j) (by omega) hi
  have up := frame_bounds (j := j/2) (by omega) (by omega)
  have fields := heap.readback j (by omega) hi
  have par := heap.readback (j/2) (by omega) (by omega)
  have get (i : Nat) := live_word mem j i node.1.align
  have small := Frames.addr_nat (j := j/2) (by omega)
  have current := Frames.addr_nat (j := j) (by omega)
  refine ⟨ports,?_,(get 0 start).trans ((congrArg (BitVec.zeroExtend 64) fields.start).trans list),
    (get 4 start).trans ((congrArg (BitVec.zeroExtend 64) fields.finish).trans list),?_,
    (live_word mem (j/2) 12 up.1.align md).trans
      ((congrArg (BitVec.zeroExtend 64) par.modulus).trans modulus),
    fit,node.1,up.1,slot_span space,node.2.trans space.1,up.2.trans space.1,?_⟩
  · rw [ref]
    intro eq
    rw [eq] at current
    change 0x92040 = _ at current
    omega
  · refine (get 20 child).trans ((congrArg (BitVec.zeroExtend 64) fields.parent).trans ?_)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
  · intro eq
    have a : (8 : Word).toNat = 8 := rfl
    have b : (24 : Word).toNat = 24 := rfl
    have same := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add_of_lt (by omega),BitVec.toNat_add_of_lt (by omega)] at same
    omega

def buf (j : Nat) := Frames.w (0x80000 + 72 * Frames.leafNo j)

private theorem triple_bounds : ∀ i : Fin 824, 412 ≤ i.val →
    ((buf i.val).truncate 32).zeroExtend 64 = buf i.val ∧
    0x80000 ≤ (buf i.val).toNat ∧ (buf i.val).toNat + 72 ≤ 0x92000 ∧
    (buf i.val).toNat % 8 = 0 := by
  decide +kernel

theorem fresh (a : Seeking m s u w j) (r : Loaded m h seed ra sp s) (ok : tipAt w j d) :
    FreshTip m u (addr j) (addr (j/2)) (buf j) (u.getMem (addr j + 32)) d := by
  obtain ⟨base,tip,lim,tr,room⟩ := ok
  have parent := table a.live r a.link base
  obtain ⟨_,_,_,_,x,y,heap,mem⟩ := a.live.installed r a.link
  have hi := base.2.1
  have fields := heap.readback j (by omega) hi
  have get (i : Nat) := live_word mem j i parent.nodeSpan.align
  obtain ⟨small,low,high,align⟩ := triple_bounds ⟨j,hi⟩ tip
  have triple : TopHash.triple u = buf j := by
    rw [TopHash.triple,a.frame]
    exact (get 40 tr).trans ((congrArg (BitVec.zeroExtend 64) (fields.triple tip)).trans small)
  have par : TopHash.parent u = addr (j/2) := by rw [TopHash.parent,a.frame]; exact parent.parent
  have slot : TopHash.slot u = d := by
    rw [TopHash.slot,a.frame]
    have p := parent.finish
    change (extractWord32 (u.getMem (addr j + 0#64)) 1).zeroExtend 64 = d at p
    rw [BitVec.add_zero] at p
    exact p
  have node : TopHash.Span (u.getReg .x4) 64 := a.frame.symm ▸ parent.nodeSpan
  refine ⟨a.pc,a.frame,by rw [a.frame]; exact parent.nonroot,?_,?_,triple,
    by rw [TopHash.header,a.frame],par,?_,slot,?_,⟨parent.ports,node,?_⟩,
    ⟨node,par.symm ▸ parent.upSpan,slot.symm ▸ parent.space,?_,?_⟩⟩
  · have left := fields.left
    rw [if_neg (by omega)] at left
    rw [field,a.frame]
    exact (get 16 base.2.2.2.1).trans (congrArg (BitVec.zeroExtend 64) left)
  · rw [field,field,a.frame,parent.finish,get 8 lim]
    rw (config := {transparency := .default}) [fields.limit]; exact room
  · rw [TopHash.start,a.frame]
    have start := parent.start
    rw [← first_eq] at start
    exact start
  · rw [TopHash.modulus,par]; exact parent.modulus
  · rw [triple]
    exact ⟨le_trans (by decide) low,le_trans high (by decide),align⟩
  · rw [a.frame,slot]; exact parent.before
  · rw [par,slot]; exact parent.upBefore

#print axioms slot_span
#print axioms frame_bounds
#print axioms table
#print axioms fresh
end Alias29.U2752.HT3.Launch.Group
