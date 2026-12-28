import Uniform2752JoinTip
import SignRouteTipSlot

/-! The store block for an arbitrary nonce at a lower tip. All such
tips have parent modulus one, including the 119-bit doubled leaves. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (seekPC)
open TopHash (slot start stored)
open HT3.Matched (Table)
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

variable {l : Layer} {s u : MachineState} {n : Nat} {a : BitVec 256}

def halves (w x y : Word) :=
  replaceWord32 (replaceWord32 w 0 (x.truncate 32)) 1 (y.truncate 32)

private theorem zero (x y : Word) : TopHash.residue 1 x y = 0 := by
  apply BitVec.eq_of_toNat_eq
  unfold TopHash.residue
  exact (Uniform2752.JoinLabel.rem_val (b := 1)
    (by unfold Uniform2752.JoinLabel.Fits; decide) _).trans (Nat.mod_one _)

theorem store_mem (data : Parsed l s a) (h : Table s n 1) (z : Word) :
    (stored s (codeBase l)).getMem z =
      if z = TopHash.slot s + 24 then halves (s.getMem (TopHash.slot s+24)) 0 0
      else if z = TopHash.slot s + 16 then halves (s.getMem (TopHash.slot s+16)) (s.getReg .x17) 0
      else if z = TopHash.slot s + 8 then high l a
      else if z = TopHash.slot s then a.extractLsb' 0 64
      else s.getMem z := by
  have modulus : TopHash.modulus s = 1 := h.modEq
  have raw : (stored s (codeBase l)).getMem z =
      if z = TopHash.slot s + 24 then halves (s.getMem (TopHash.slot s+24))
        (TopHash.residue (TopHash.modulus s) (s.getReg .x13) (s.getReg .x14)) 0
      else if z = TopHash.slot s + 16 then halves (s.getMem (TopHash.slot s+16)) (s.getReg .x17) (s.getReg .x18)
      else if z = TopHash.slot s + 8 then s.getReg .x15
      else if z = TopHash.slot s then s.getReg .x13
      else s.getMem z := by
    simp only [stored,SymState.toState_getMem,TopHash.store.res,memEval_cons,memEval_nil,
      Addr.eval,E.eval,UnOp.eval,BinOp.eval,BitVec.add_zero]
    rfl
  rw [raw,modulus,zero,data.right,data.hi,data.lo]

structure Written (s u : MachineState) (n : Nat) : Prop where
  regs : RegsPreserved [.x8,.x9,.x16,.x19] s u
  dst : u.getReg .x8 = TopHash.slot s
  cur : u.getReg .x16 = start s
  layout : TopTwins.Layout u n
  lo : u.getMem (TopHash.slot s) = s.getReg .x13
  hi : u.getMem (TopHash.slot s+8) = s.getReg .x15
  links : u.getMem (TopHash.slot s+16) = halves (s.getMem (TopHash.slot s+16)) (s.getReg .x17) 0
  flags : u.getMem (TopHash.slot s+24) = halves (s.getMem (TopHash.slot s+24)) 0 0
  keep : ∀ z : Word, z.toNat < (TopHash.slot s).toNat ∨ (TopHash.slot s).toNat+32 ≤ z.toNat →
    u.getMem z = s.getMem z

theorem store (data : Parsed l s a) (h : Table s n 1) :
    ∃ u, Steps image s 18 33 u ∧ u.pc = TopSeek.loc (seekPC l) (matched l + 43) ∧
      Written s u n := by
  have go := h.space.steps_shared (site l).pair (data.pc.trans (by cases l <;> rfl))
  let u := stored s (codeBase l)
  have regs : RegsPreserved [.x8,.x9,.x16,.x19] s u := SymState.regsPreserved rfl s _
  have frame : u.getReg .x4 = s.getReg .x4 := regs _ (by decide)
  have dst : u.getReg .x8 = TopHash.slot s := rfl
  have cur : u.getReg .x16 = start s := rfl
  have ne (d e : Word) (q : d ≠ e) : TopHash.slot s + d ≠ TopHash.slot s + e :=
    fun eq => q ((BitVec.add_right_inj _).mp eq)
  have ne0 (d : Word) (q : 0 ≠ d) : TopHash.slot s ≠ TopHash.slot s + d := by simpa using ne 0 d q
  refine ⟨u,go,by cases l <;> rfl,regs,dst,cur,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · rw [cur]; exact h.aligned
    · rw [cur,dst]; exact h.count
    · rw [dst]; exact h.space.dest.hi
    · rw [frame]; exact h.space.nodeFrame.align
    · rw [frame,cur]; exact le_trans (Nat.add_le_add_left (by decide : 8 ≤ 64) _) h.before
  · unfold u
    rw [store_mem data h,if_neg (ne0 _ (by decide)),if_neg (ne0 _ (by decide)),
      if_neg (ne0 _ (by decide)),if_pos rfl,data.lo]
  · unfold u
    rw [store_mem data h,if_neg (ne _ _ (by decide)),if_neg (ne _ _ (by decide)),if_pos rfl,data.hi]
  · unfold u
    rw [store_mem data h,if_neg (ne _ _ (by decide)),if_pos rfl]
  · unfold u
    rw [store_mem data h,if_pos rfl]
  · intro z gap
    have upper := h.space.dest.hi
    have bound : MEMORY_BYTES < 2^64 := by decide
    have outside (d : Word) (hd : d.toNat < 32) : z ≠ TopHash.slot s + d := by
      intro e
      rw [e,BitVec.toNat_add_of_lt (by omega)] at gap
      omega
    unfold u
    rw [store_mem data h,if_neg (outside _ (by decide)),if_neg (outside _ (by decide)),
      if_neg (outside _ (by decide)),if_neg (by rintro rfl; omega)]

#print axioms store
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
