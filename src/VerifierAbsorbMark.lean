import VerifierAbsorbState

/-! Fetch the absorbing mark at absolute index plain+i. The shift
for a short first digit is disabled for every suffix position. -/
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

open LayerDraw (row)

structure Loaded (s u w : MachineState) (l : Fin 4) (v : Draw.Entry l.val)
    (i : Fin 9) (g : Tier) : Prop where
  pc : w.pc = g.pc + 84
  node : FoldRound.Represents (w.getReg .x10) (w.getReg .x11) (w.getReg .x12) (markNode s l i)
  low : w.getReg .x13 = BitVec.ofNat 64 (address s l i).low
  tree : w.getReg .x14 = BitVec.ofNat 64 (address s l i).tree
  start : w.getReg .x15 = BitVec.ofNat 64 (Absorb.start l v i)
  count : w.getReg .x16 = BitVec.ofNat 64 (digit l v i)
  regs : RegsPreserved Plain.scratch u w
  mem : ∀ q, w.getMem q = u.getMem q

variable {s u : MachineState} {l : Fin 4} {v : Draw.Entry l.val} {g : Tier}
  {i : Fin 9} {ys : Ends}

private theorem header (a : Control s u l v) (i : Fin 9) :
    (BitVec.ofNat 64 l.val <<< (12 : Nat)) ||| (LayerDraw.leaf s l <<< (16 : Nat)) |||
      (BitVec.ofNat 64 (index l i.val) <<< (28 : Nat)) = BitVec.ofNat 64 (address s l i).low := by
  have shift : ∀ j : Fin 4, (BitVec.ofNat 64 j.val <<< (12 : Nat)) =
      BitVec.ofNat 64 (j.val * 2^12) := by decide
  have cap := index_le l i.isLt.le
  have lim := a.bound
  have first := bv_or_shift_eq_add (a := l.val * 2^12) (k := 16) (b := (LayerDraw.leaf s l).toNat)
    (by omega) (by decide) (by omega)
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at first
  rw [shift,first,address,Address.low,Nat.mod_eq_of_lt (show l.val < 16 by omega),
    Nat.mod_eq_of_lt lim,Nat.mod_eq_of_lt (show index l i.val < 32 by omega)]
  exact bv_or_shift_eq_add (by omega) (by decide) (by omega)

private theorem valid (i : Fin 9) (ptr : u.getReg .x4 = row l)
    (pos : u.getReg .x25 = BitVec.ofNat 64 (index l i.val))
    (field : u.getMem (row l + 80#64) = Plain.record l 0) : markRun.res.obligs u := by
  simp only [Result.obligs,markRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
    ptr,pos,field]
  clear ptr pos field
  revert l i
  decide +kernel

theorem mark (a : Live s u l v g i.val ys) (hi : i.val < g.stop) :
    ∃ w, Steps image u 21 21 w ∧ Loaded s u w l v i g := by
  have field : u.getMem (row l + 80) = Plain.record l 0 := by
    have eq : ∀ j : Fin 4, BitVec.ofNat 64 ((control j ++ [0]).getD 10 0) = Plain.record j 0 :=
      by decide +kernel
    exact (a.data l 10).trans (eq l)
  have run := symRun_reloc markRun rfl (markAt g) u (a.pc.trans (if_pos hi))
    (valid i a.ptr a.pos field)
  rw [show markRun.res.pc.eval u = 0x1000#64 + 84#64 by rfl,bv_reloc_pc0] at run
  obtain ⟨loc,whereD,_⟩ := locations l i
  have addr : u.getMem (u.getReg .x4 + 80) + (u.getReg .x25 <<< (5 : Nat)) = markPtr l i := by
    rw [a.ptr,field,a.pos,loc]
  have cnt : u.getMem ((u.getReg .x25 <<< (3 : Nat)) + 16384#64) =
      BitVec.ofNat 64 (digit l v i) := by rw [a.pos,whereD,a.word]
  have width : u.getMem (row l + 48) = BitVec.ofNat 64 ((layer l.val).width - 1) := a.data l 6
  refine ⟨_,run,⟨rfl,?_,?_,?_,?_,cnt,
    SymState.regsPreserved (st := markRun.res.st) (by decide) u _,fun _ => rfl⟩⟩
  · let b := u.getMem (u.getReg .x4 + 80) + (u.getReg .x25 <<< (5 : Nat))
    change FoldRound.Represents (u.getMem b) (u.getMem (b+8)) (u.getMem (b+16)) _
    rw [show b = _ from addr]
    exact a.marks i
  · change (u.getReg .x1 <<< (12 : Nat)) ||| (u.getReg .x26 <<< (16 : Nat)) |||
      (u.getReg .x25 <<< (28 : Nat)) = _
    rw [a.layerWord,a.leaf,a.pos,header a.toControl]
  · change u.getReg .x27 = BitVec.ofNat 64 (LayerDraw.tree s l).toNat
    rw [a.tree,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · change u.getMem (u.getReg .x4 + 48) -
      (if (u.getReg .x25).ult (0#64) then 1#64 else 0#64) -
      u.getMem ((u.getReg .x25 <<< (3 : Nat)) + 16384#64) = _
    rw [cnt,a.ptr,width,if_neg (by rw [BitVec.ult_iff_toNat_lt]; exact Nat.not_lt_zero _),
      BitVec.sub_zero]
    exact (endpoint a.toControl i).1

end Alias29.U2752.Verifier.Absorb
