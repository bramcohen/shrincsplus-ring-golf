import VerifierPlainState

/-! Execute the cut load and the 20 mark instructions. Their three
node words come from the signature, the count comes from the decoded
prefix and the two header words use the current layer and position. -/
namespace Alias29.U2752.Verifier.Plain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open PairWrite (Ends)
open LayerDraw (row partAt)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

variable {s t o u : MachineState} {l : Fin 4} {v : Draw.Entry l.val} {xs ys : Ends} {i : Nat}

private theorem valid (hi : i < (layer l.val).plain)
    (ptr : u.getReg .x4 = row l) (ix : u.getReg .x25 = BitVec.ofNat 64 i)
    (field : u.getMem (row l + 80#64) = record l 0) : load.res.obligs u := by
  simp only [Result.obligs,load.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
    ptr,ix,field]
  clear ptr ix field
  revert l i
  decide +kernel

private theorem locations : ∀ l : Fin 4, ∀ i < (layer l.val).plain,
    record l 0 + (BitVec.ofNat 64 i <<< (5 : Nat)) = record l i ∧
    8192 ≤ (record l i).toNat ∧ 8192 ≤ (record l i + 8).toNat ∧
    8192 ≤ (record l i + 16).toNat ∧
    (BitVec.ofNat 64 i <<< (3 : Nat)) + 16384#64 =
      BitVec.ofNat 64 (RankFront.output + 8*i) ∧
    8192 ≤ (BitVec.ofNat 64 (RankFront.output + 8*i)).toNat := by decide +kernel

theorem mark (d : Input s t o l v xs) (a : Live o u l ys i) (hi : i < (layer l.val).plain) :
    let w := load.res.toState u
    Steps image u 21 21 w ∧ w.pc = 9020 ∧
    ChainDigit.Args w (address s l i) (start l v i) (digit l v i) (xs i) ∧
    RegsPreserved scratch u w ∧ w.getReg .x14 = u.getReg .x27 ∧
    ∀ q, w.getMem q = u.getMem q := by
  have data := a.rows hi.le d.data
  have ptr := (a.regs .x4 (by decide)).trans d.ptr
  have pos := (a.regs .x26 (by decide)).trans d.leaf
  have field : u.getMem (row l + 80) = record l 0 := by
    have eq : ∀ j : Fin 4, BitVec.ofNat 64 ((control j ++ [0]).getD 10 0) = record j 0 :=
      by decide +kernel
    exact (data l 10).trans (eq l)
  have st := symRun_sound load (partAt 190 21 (by decide)) u (a.pc.trans (if_pos hi))
    (valid hi ptr a.ix field)
  obtain ⟨loc,low,mid,top,whereD,above⟩ := locations l i hi
  have addr : u.getMem (u.getReg .x4 + 80) + (u.getReg .x25 <<< (5 : Nat)) = record l i := by
    rw [ptr,field,a.ix,loc]
  have count : u.getMem ((u.getReg .x25 <<< (3 : Nat)) + 16384#64) =
      BitVec.ofNat 64 (digit l v i) := by
    rw [a.ix,whereD,a.read hi.le _ above,digit,dif_pos hi]
    exact d.word ((⟨i,hi⟩ : Fin _).castAdd 9)
  have width : u.getMem (row l + 48) = BitVec.ofNat 64 ((layer l.val).width - 1) := data l 6
  have cuts : u.getMem (row l + 56) = BitVec.ofNat 64 (layer l.val).cuts := data l 7
  refine ⟨st,rfl,⟨⟨?_,?_,?_⟩,?_,?_,?_,count⟩,
    SymState.regsPreserved (st := load.res.st) (by decide) u _,rfl,fun _ => rfl⟩
  · change u.getMem (u.getMem (u.getReg .x4 + 80) + (u.getReg .x25 <<< (5 : Nat))) = _
    rw [addr,a.read hi.le _ low,d.marks.low i hi]
  · change u.getMem (u.getMem (u.getReg .x4 + 80) + (u.getReg .x25 <<< (5 : Nat)) + 8) = _
    rw [addr,a.read hi.le _ mid,d.marks.mid i hi]
  · change u.getMem (u.getMem (u.getReg .x4 + 80) + (u.getReg .x25 <<< (5 : Nat)) + 16) = _
    rw [addr,a.read hi.le _ top,d.marks.high i hi]
  · change (u.getReg .x1 <<< (12 : Nat)) ||| (u.getReg .x26 <<< (16 : Nat)) |||
      (u.getReg .x25 <<< (28 : Nat)) = _
    rw [a.saved,d.index,pos,a.ix,header d hi]
  · change u.getReg .x27 = BitVec.ofNat 64 (LayerDraw.tree s l).toNat
    rw [a.regs .x27 (by decide),d.tree,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · change u.getMem (u.getReg .x4 + 48) -
      (if (u.getReg .x25).ult (u.getMem (u.getReg .x4 + 56)) then 1 else 0) -
      u.getMem ((u.getReg .x25 <<< (3 : Nat)) + 16384#64) = _
    rw [count,ptr,width,cuts,a.ix]
    exact (endpoint d hi).1

end Alias29.U2752.Verifier.Plain
