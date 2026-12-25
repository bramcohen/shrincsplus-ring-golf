import Alias29RingMetadata
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200

open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

open Digest Loop Retry FieldTree.Sr
noncomputable section
variable {s n k i x t q P} {seed : BitVec 128} {v u : MachineState} {y c z d}


structure Support (x : Accepted) (y : List Nat × Node) (u : MachineState) : Prop where
  sp : StackMS u 192
  high : (u.getReg .x2).toNat ≤ Pre.RO_MS
  arg : u.getReg .x12 = BitVec.ofNat 64 (Pre.position x)
  tab : MsTabAt u (BitVec.ofNat 64 (table (height x))) (height x)
  first : Up0At u (BitVec.ofNat 64 Pre.RODATA_LO)
  ready : Pre.UBFAt u (Pre.position x/512) (Pre.first x) (y.2.toNat % Pre.htCarryT 0) (BitVec.ofNat 64 Pre.RODATA_LO)

theorem support (h : Start P q s n k i x t) (g : ∀ u, P u → Pre.Inputs seed u)
    (a0 : ∀ u, P u → dp u 0)
    (p : Pre.Prepared (st240 t) (Pre.position x) (Pre.first x) v y c)
    (e : Entered (entryConditions h g p) u z d) : Support x y u := by
  obtain ⟨w,j,a,b,r,_⟩ := h.source
  obtain ⟨_,⟨al,lo,hi⟩,high⟩ := g w a
  have st : (st240 t).getReg .x2 = w.getReg .x2 := congrArg Prod.fst (r.2.2.2.2.1.trans b.2.2.1)
  have vs : v.getReg .x2 = w.getReg .x2 := (p.regs _ (by decide)).trans st
  have sp : (u.getReg .x2).toNat = (w.getReg .x2).toNat - 80 := by
    rw [e.call.sp,vs,BitVec.toNat_add]
    change ((w.getReg .x2).toNat + 18446744073709551536)%2^64=_
    omega
  unfold MS_TAB_END at lo
  unfold Pre.RO_MS at high
  have read (q : Word) (l : q.toNat = 4320 ∨ 65536 ≤ q.toNat ∧ q.toNat < 262144 ∨ 16771056 ≤ q.toNat) :
      v.getMem q = t.getMem q := by
    apply p.mem
    simp only [Pre.ranges,stk,Pre.ADDR_UB,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,st]
    omega
  have save (q : Word) (l : 18688 ≤ q.toNat ∧ q.toNat < 262144 ∨ 16771056 ≤ q.toNat) :
      u.getMem q = v.getMem q := by
    apply e.frame
    simp only [regions,stk,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,vs]
    omega
  have ub (i : Nat) (l : i ≤ 144) : u.getMem (Pre.ubA i) = v.getMem (Pre.ubA i) := by
    apply save
    unfold Pre.ubA Pre.ADDR_UB
    rw [bv_ofNat_toNat_of_lt (by omega)];omega
  have hgt := (fit x).2
  have highMem (q : Word) (l : 16771056 ≤ q.toNat) : u.getMem q = t.getMem q :=
    (save _ (.inr l)).trans (read _ (.inr (.inr l)))
  refine ⟨by unfold StackMS MS_TAB_END MEMORY_BYTES;rw [sp];omega,
    by unfold Pre.RO_MS;omega,
    e.call.arg.trans ((read _ (by decide)).trans (Pre.lowWords r).1),?_,
    ⟨?_,by decide,by change (u.getReg .x2).toNat ≤ 16775792;omega,by decide,?_⟩,?_⟩
  · intro i hi
    rw [highMem]
    · exact msTable h.state.data _ (by omega) i hi
    · rw [←BitVec.ofNat_add]
      unfold table Pre.RO_MS
      rw [bv_ofNat_toNat_of_lt (by omega)];omega
  · intro i hi
    rw [highMem]
    · exact allMeta h.state.data 0 (by decide) i hi
    · rw [←BitVec.ofNat_add];unfold Pre.RODATA_LO
      rw [bv_ofNat_toNat_of_lt (by omega)];omega
  · apply dp.keep (t:=u) (by decide) (a0 w a)
    intro q l h
    rw [save _ (by omega),read _ (by omega),r.2.2.2.2.2.1 _ (by omega)]
    exact b.1 _ (by omega)
  · obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := p.ub
    exact ⟨(ub 0 (by decide)).trans h0,(ub 8 (by decide)).trans h1,(ub 48 (by decide)).trans h2,
      (ub 56 (by decide)).trans h3,(ub 96 (by decide)).trans h4,(ub 104 (by decide)).trans h5,
      (ub 112 (by decide)).trans h6,(ub 120 (by decide)).trans h7,(ub 144 (by decide)).trans h8⟩
#print axioms support
end
end Alias29.Images.Ring
