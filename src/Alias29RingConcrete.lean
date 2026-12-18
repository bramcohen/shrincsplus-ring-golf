import Alias29RingSource
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 60000
set_option maxRecDepth 1300
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

open Digest Loop Retry FieldTree.Sr
noncomputable section

variable {s n k i x t q P} {seed : BitVec 128} {v : MachineState} {y c}
theorem payload (h : Start P q s n k i x t) (g : ∀ u, P u → Pre.Inputs seed u)
    (p : Pre.Prepared (st240 t) (Pre.position x) (Pre.first x) v y c) :
    Plan.Same (entryConditions h g p).plan (logical seed x) := by
  let o := entryConditions h g p
  obtain ⟨u,z,a,b,d,_⟩ := h.source
  obtain ⟨_,sp,_⟩ := g u a
  have st : (st240 t).getReg .x2 = u.getReg .x2 := congrArg Prod.fst (d.2.2.2.2.1.trans b.2.2.1)
  have same (z : Word) (hz : 4320 ≤ z.toNat ∧ z.toNat < 4960 ∨ 5120 ≤ z.toNat ∧ z.toNat ≤ 5160) :
      v.getMem z = t.getMem z := by
    apply p.mem
    simp only [Pre.ranges,stk,Pre.ADDR_UB,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,st]
    have l := sp.2.1
    unfold MS_TAB_END at l
    omega
  obtain ⟨aa,bb,ll,dig⟩ := sourceValues d
  obtain ⟨_,_,_,_,e6,e7,_⟩ := entry v p.pc o.sp
  refine ⟨congrArg Ring.header ((same 4320#64 (by decide)).trans (Pre.lowWords d).1),rfl,rfl,?_,?_⟩
  · intro j l
    refine itemEq (x:=x) o.rodata (e6.trans ((same _ (by decide)).trans aa)) (e7.trans ((same _ (by decide)).trans bb)) j l ?_
    have eq : 5120 ≤ (alignToDword (digitAt j)).toNat ∧ (alignToDword (digitAt j)).toNat ≤ 5160 := by
      rw [alignToDword_toNat,digitAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [←dig j l,MachineState.getByte,MachineState.getByte,o.keep _ (by unfold MS_TAB_END;omega),same _ (.inr eq)]
  · change SameLow (v.getMem 5160#64) ((clean x).getMem 5160#64) 56
    rw [same _ (by decide)];exact ll

def program (key : BitVec 128) (x : Accepted) := (logical key x).rounds 45 (fun _ => 0)
theorem execution (h : Start P q s n k i x t) (g : ∀ u, P u → Pre.Inputs seed u)
    (p : Pre.Prepared (st240 t) (Pre.position x) (Pre.first x) v y c) :
    SimRun Sign.image v (program seed x) 32889410 (Reached (entryConditions h g p)) := by
  have g0 := traverse (entryConditions h g p)
  rw [(payload h g p).runEq] at g0
  exact g0
#print axioms execution
end
end Alias29.Images.Ring
