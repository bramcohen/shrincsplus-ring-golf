import VerifierAbsorbState

/-! Move the live node into x10, x11 and x12, save the endpoint,
insert the high bit and execute the actual tier branch. -/
namespace Alias29.U2752.Verifier.Absorb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open Uniform2753.CountScreen (Row)
open PairWrite (Ends Bank Prefix src dst)
open FoldRound (Node Address)
open PairSelector hiding row
open Pairs (selectorBase Selectors)
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 950000

def saveScratch : List Reg := [.x5,.x6,.x10,.x11,.x12,.x24,.x25]

structure Saved (w z : MachineState) (l : Fin 4) (i : Fin 9) (g : Tier) (y : Node) : Prop where
  pc : z.pc = if i.val+1 < g.stop then g.pc else g.pc + 304
  pos : z.getReg .x25 = BitVec.ofNat 64 (index l (i.val+1))
  lo : z.getMem (src (index l i.val) 0) = y.extractLsb' 0 64
  mid : z.getMem (src (index l i.val) 8) = y.extractLsb' 64 64
  mask : z.getReg .x24 = Plain.insert (w.getReg .x24) (index l i.val) y
  regs : RegsPreserved saveScratch w z
  mem : ∀ p, p ≠ src (index l i.val) 0 → p ≠ src (index l i.val) 8 → z.getMem p = w.getMem p

variable {w : MachineState} {l : Fin 4} {i : Fin 9} {g : Tier} {y : Node}

theorem addr {j d : Nat} (hj : j < 22) (hd : d ≤ 8) :
    (src j d).toNat = 5648 + 16*j + d := by
  unfold src
  rw [bv_ofNat_toNat_of_lt (by omega)]

private theorem valid {j : Nat} (hj : j < 22) (pos : w.getReg .x25 = BitVec.ofNat 64 j) :
    saveRun.res.obligs w := by
  simp only [Result.obligs,saveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,pos]
  clear pos
  revert j
  decide +kernel

private theorem next (pos : w.getReg .x25 = BitVec.ofNat 64 (index l i.val))
    (limit : w.getReg .x3 = BitVec.ofNat 64 (index l g.stop)) :
    saveRun.res.pc.eval w + (g.pc + 256 - 0x1000#64) =
      if i.val+1 < g.stop then g.pc else g.pc + 304 := by
  change (if (w.getReg .x25 + 1#64).ult (w.getReg .x3) then 3840#64 else 4144#64) + _ = _
  have m := index_le l i.isLt
  have n := index_le l g.bounds.2
  have key : (w.getReg .x25 + 1#64).ult (w.getReg .x3) ↔ i.val+1 < g.stop := by
    rw [pos,limit,BitVec.ult_iff_toNat_lt,bv_ofNat_add]
    unfold index at m n ⊢
    rw [bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    omega
  rw [if_congr key rfl rfl]
  split
  · rw [bv_reloc_off g.pc 256 3840#64 0#64 (by decide),BitVec.add_zero]
  · exact bv_reloc_off g.pc 256 4144 304 (by decide)

theorem store (pc : w.pc = g.pc + 256) (pos : w.getReg .x25 = BitVec.ofNat 64 (index l i.val))
    (limit : w.getReg .x3 = BitVec.ofNat 64 (index l g.stop)) (live : FoldRound.live w y) :
    ∃ z, Steps image w 12 12 z ∧ Saved w z l i g y := by
  have cap : index l i.val < 22 := by
    have := index_le l i.isLt
    unfold index at *
    omega
  have run := symRun_reloc saveRun rfl (saveAt g) w pc (valid cap pos)
  have offsets : ∀ j < 22,
      (BitVec.ofNat 64 j <<< (4 : Nat)) + 5648#64 = src j 0 ∧
      (BitVec.ofNat 64 j <<< (4 : Nat)) + 5656#64 = src j 8 ∧
      src j 0 ≠ src j 8 := by decide +kernel
  obtain ⟨lo,mid,ne⟩ := offsets _ cap
  let z := saveRun.res.st.toState w (saveRun.res.pc.eval w + (g.pc + 256 - 0x1000#64))
  have mem (p : Word) : z.getMem p =
      if p = src (index l i.val) 8 then w.getReg .x7 else
        if p = src (index l i.val) 0 then w.getReg .x6 else w.getMem p := by
    unfold z
    rw [SymState.toState_getMem]
    simp only [saveRun.res,memEval,Addr.eval,E.eval,BinOp.eval,pos]
    change (if p = (BitVec.ofNat 64 (index l i.val) <<< (4 : Nat)) + 5656#64 then _ else
      if p = (BitVec.ofNat 64 (index l i.val) <<< (4 : Nat)) + 5648#64 then _ else _) = _
    rw [lo,mid]
  obtain ⟨low,high,top⟩ := FoldRound.Represents.parts live
  refine ⟨z,run,⟨next pos limit,?_,?_,?_,?_,
    SymState.regsPreserved (st := saveRun.res.st) (by decide) w _,?_⟩⟩
  · change w.getReg .x25 + 1#64 = _
    rw [pos,index,index,← Nat.add_assoc,bv_ofNat_add]
  · rw [mem,if_neg ne,if_pos rfl,low]
  · rw [mem,if_pos rfl,high]
  · change w.getReg .x24 ||| (w.getReg .x31 <<< ((w.getReg .x25).toNat % 64)) = _
    rw [top,pos,bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    rfl
  · intro p a b
    rw [mem,if_neg b,if_neg a]

end Alias29.U2752.Verifier.Absorb
