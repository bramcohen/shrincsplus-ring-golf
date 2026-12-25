import Alias29RingJoint
import Alias29RingSaves
import Alias29RingStable
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 20000
set_option Elab.async false
set_option maxRecDepth 4200

open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

open Digest Loop Retry FieldTree.Sr
noncomputable section
variable {s n k i x t q P} {seed : BitVec 128} {v u : MachineState} {y c z d}

open FieldTree.Sr.Path

def leafIndex (x : Accepted) := ((Fields.route x).1.val % 2^height x) + 2^height x

def below (s : MachineState) := (s.getReg .x2).toNat - 80

structure Returned (x : Accepted) (y : List Nat × Node) (s t : MachineState) (r : ResultPair) : Prop where
  pcRet : t.pc = pc 240
  sp : t.getReg .x2 = BitVec.ofNat 64 (below s)
  address : t.getReg .x23 = BitVec.ofNat 64 (heap (height x))
  pointer : t.getReg .x18 = BitVec.ofNat 64 (leafIndex x)
  regs : RegsPreserved (.x2 :: rdClob ++ [.x24]) s t
  back : ∀ j ∈ saves (below s) s, t.getMem (BitVec.ofNat 64 j.1) = j.2
  result : match r with
    | none => t.getReg .x10 = 0#64
    | some (p,a) => t.getReg .x10 = 1#64 ∧ PairAt t (BitVec.ofNat 64 (heap (height x))) (ftsShape (height x)) p ∧
      Sr.WDigs t ((decodeHWotsTarget 0 (y.2.toNat % Pre.htCarryT 0) a).getD []) (htL 0)

theorem leaf_bound (x : Accepted) : leafIndex x / 2^height x = 1 := by
  have h := Nat.mod_lt (Fields.route x).1.val (by positivity : 0 < 2^height x)
  rw [leafIndex,Nat.add_div_right _ (by positivity),Nat.div_eq_of_lt h]

theorem readSource {j t : MachineState} {x : Accepted} (b : Caller.Signed j t x) :
    t.getMem 4368#64 = BitVec.ofNat 64 ((Fields.route x).1.val % 2^height x) := by
  exact (congrFun b.2.2.2.2.2.2 4368#64).trans (sourceRaw _ _).1

theorem slotRead (h : Start P q s n k i x t) (g : ∀ u, P u → Pre.Inputs seed u)
    (p : Pre.Prepared (st240 t) (Pre.position x) (Pre.first x) v y c) : v.getMem 4368#64 = BitVec.ofNat 64 ((Fields.route x).1.val % 2^height x) := by
    obtain ⟨m,n,d,l,b,_⟩ := h.source
    have a : (st240 t).getReg .x2 = m.getReg .x2 := congrArg Prod.fst (b.2.2.2.2.1.trans l.2.2.1)
    have eq : v.getMem 4368#64 = t.getMem 4368#64 := by
      apply p.mem
      simp only [Pre.ranges,stk,Pre.ADDR_UB,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,a]
      have sm := (g m d).2.1.2.1
      unfold MS_TAB_END at sm
      have : (4368#64).toNat = 4368 := rfl
      omega
    exact eq.trans (readSource b)

theorem spBelow {a : BitVec 64} (sp : StackMS v 112)
    (e : a = v.getReg .x2 + 18446744073709551536#64) : a = BitVec.ofNat 64 (below v) := by
  have lo := sp.2.1
  unfold MS_TAB_END at lo
  rw [e]
  have h : below v + 80 = (v.getReg .x2).toNat := by unfold below;omega
  have h' : BitVec.ofNat 64 (below v) + 80#64 = v.getReg .x2 := by
    rw [bv_ofNat_add _ 80,h];simp
  exact (congrArg (fun z => z + 18446744073709551536#64) h'.symm).trans
    ((BitVec.add_assoc _ _ _).trans (BitVec.add_zero _))

theorem backs {w : MachineState} {r : ResultPair} {b : ExecCost}
    (h : Start P q s n k i x t) (g : ∀ u, P u → Pre.Inputs seed u)
    (p : Pre.Prepared (st240 t) (Pre.position x) (Pre.first x) v y c)
    (e : Entered (entryConditions h g p) u z d)
    (f : Found x y u w r b) : ∀ j ∈ saves (below v) v, w.getMem (BitVec.ofNat 64 j.1) = j.2 := by
  have sp := (entryConditions h g p).sp
  obtain ⟨pc',regs,mem⟩ := f.ret
  obtain ⟨a,j,l,m⟩ := e.reached
  have lo := sp.2.1
  have hi := sp.2.2
  unfold MS_TAB_END at lo
  unfold MEMORY_BYTES at hi
  have sp' := spBelow sp e.call.sp
  intro z hz
  have hq : below v+80=(v.getReg .x2).toNat := by unfold below;omega
  have bds := savedBounds v _ z hz
  have za : z.1 < 2^64 := by omega
  have hheap := (limitsSearch (fit x)).2.2.2.2.2
  unfold MS_STATE at hheap
  rw [mem,MachineState.getMem,m]
  · exact (l.frame _ (by rw [bv_ofNat_toNat_of_lt za];simp only [regions,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true];omega)).trans (savedStack v _ hq z hz)
  · simp only [frameSearch,uMem,Pre.ADDR_UB,List.cons_append,List.nil_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stk,sp',MS_STATE,MS_TAB_END]
    rw [bv_ofNat_toNat_of_lt za,bv_ofNat_toNat_of_lt (by omega)]
    omega

theorem returnsRegs {w : MachineState} {r : ResultPair} {b : ExecCost}
    (h : Start P q s n k i x t) (g : ∀ u, P u → Pre.Inputs seed u)
    (p : Pre.Prepared (st240 t) (Pre.position x) (Pre.first x) v y c)
    (e : Entered (entryConditions h g p) u z d)
    (f : Found x y u w r b) : RegsPreserved (.x2 :: rdClob ++ [.x24]) v w := by
  have sp := (entryConditions h g p).sp
  obtain ⟨pc',regs,mem⟩ := f.ret
  intro a h
  have rmem : a ∉ Startup.callerClob := by
    have he : ∀ r ∈ Startup.callerClob, r ∈ Reg.x2 :: rdClob ++ [.x24] := by decide
    exact fun k => h (he _ k)
  rw [regs a rmem]
  have o : a=.x0 ∨ a=.x25 ∨ a=.x26 ∨ a=.x27 := by revert h;cases a <;> decide
  rcases o with rfl|rfl|rfl|rfl
  · rfl
  · exact e.call.r25
  · exact e.call.r26
  · exact e.call.r27

theorem returned {w : MachineState} {r : ResultPair} {b : ExecCost}
    (h : Start P q s n k i x t) (g : ∀ u, P u → Pre.Inputs seed u)
    (p : Pre.Prepared (st240 t) (Pre.position x) (Pre.first x) v y c)
    (e : Entered (entryConditions h g p) u z d)
    (f : Found x y u w r b) : Returned x y v w r := by
  have sp := (entryConditions h g p).sp
  have idx := slotRead h g p
  obtain ⟨pc',regs,mem⟩ := f.ret
  have sp' := spBelow sp e.call.sp
  refine ⟨by rw [pc',e.call.ret];rfl,(regs _ (by decide)).trans sp',
    (regs _ (by decide)).trans e.call.save,?_,returnsRegs h g p e f,backs h g p e f,f.result⟩
  · rw [regs .x18 (by decide),e.call.index,idx,← BitVec.ofNat_add];rfl
#print axioms returned
end
end Alias29.Images.Ring
