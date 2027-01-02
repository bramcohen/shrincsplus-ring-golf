import LowerLeafFirstMark

/-! Only the selected leaf advances the lower signer's mark buffer.
The last mark is saved before the endpoint branch. -/

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000

def hashPC : Layer → Word | .ht0 => 0x4060 | .ht1 => 0x4b8c | .ht2 => 0x567c
def endpointPC (l : Layer) := hashPC l + 76
def foldPC (l : Layer) := markPC l + 32
def rounds (l : Layer) := width l - 1
def saveCost (flag : Word) := if flag = 0 then 5 else 1
def buf (l : Layer) := 0x800000 + 0x10000*layer l

def saves : List (BitVec 32) := [0x00031a63,0x00dc3023,0x00ec3423,0x00fc3823,0x018c0c13]
def markDispatch : Layer → List (BitVec 32)
  | .ht1 => LeafMark.testCode
  | _ => [0x137e8063,0x00c4ba13,0x0c0a1663]

theorem stores_at (l : Layer) : CodeAt Signer.image (markPC l) (saves ++ markDispatch l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev store.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r24 := (.bin .add (.reg .x24) (.c 24#64)) }, [(⟨(some (.reg .x24)), 16#64⟩, (.reg .x15)), (⟨(some (.reg .x24)), 8#64⟩, (.reg .x14)), (⟨(some (.reg .x24)), 0#64⟩, (.reg .x13))], [.valid ⟨(some (.reg .x24)), 16#64⟩ 8, .valid ⟨(some (.reg .x24)), 8#64⟩ 8, .valid ⟨(some (.reg .x24)), 0#64⟩ 8]⟩, (.c 0x1010#64), .fuel, 4, 4⟩
theorem store : (symRun {} (saves.drop 1) 4096#64 4) = some store.res := by rfl

variable {l : Layer} {s t : MachineState} {flag : Word} {i d k : Nat}

theorem slot_lt (hd : d < chains l) (hk : k ≤ rounds l) : slot l d k < 1134 := by
  cases l <;> simp [slot,chains,plain,width,rounds] at * <;> omega

theorem buf_range (l : Layer) : 0x800000 ≤ buf l ∧ buf l ≤ 0x820000 := by cases l <;> decide

theorem mark_nat (l : Layer) (hi : i < 1134) (p : Word) (hp : p.toNat ≤ 16) :
    (markAddr l i + p).toNat = buf l + 24*i + p.toNat := by
  have := buf_range l
  change (BitVec.ofNat 64 (buf l + 24*i) + p).toNat = _
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show buf l + 24*i < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]

structure Saved (l : Layer) (flag : Word) (s t : MachineState) (i : Nat) : Prop where
  value : flag = 0 → t.getMem (markAddr l i) = s.getReg .x13 ∧
    t.getMem (markAddr l i + 8) = s.getReg .x14 ∧ t.getMem (markAddr l i + 16) = s.getReg .x15
  frame : ∀ a : Word, (flag = 0 →
    a.toNat < buf l + 24*i ∨ buf l + 24*(i+1) ≤ a.toNat) → t.getMem a = s.getMem a

private theorem save (pc : s.pc = markPC l) (hd : s.getReg .x6 = flag)
    (dest : s.getReg .x24 = ptr l flag i) (hi : i < 1134) :
    ∃ t, Steps Signer.image s (saveCost flag) (saveCost flag) t ∧ t.pc = markPC l + 20 ∧
      RegsPreserved [.x24] s t ∧ t.getReg .x24 = ptr l flag (i+1) ∧ Saved l flag s t i := by
  let u := s.setPC (if flag = 0 then markPC l + 4 else markPC l + 20)
  have f : fetch Signer.image s = some (.base (.BNE .x6 .x0 20)) :=
    (CodeAt.fetch_at (stores_at l) 0 _ rfl s (by simpa using pc)).trans rfl
  have b : ordinaryStep s (.base (.BNE .x6 .x0 20)) = some u := by
    simp only [u,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,
      bne_iff_ne,show s.getReg .x0 = 0 from rfl,pc,hd]
    by_cases hit : flag = 0
    · rw [if_neg (not_not.mpr hit),if_pos hit]
    · rw [if_pos hit,if_neg hit]; rfl
  have su : Steps Signer.image s 1 1 u := .step f b (.refl _)
  by_cases hit : flag = 0
  · have atStore : CodeAt Signer.image (markPC l + 4) (saves.drop 1) :=
      CodeAt.sub (stores_at l) 1 4 (by cases l <;> decide)
    have upc : u.pc = markPC l + 4 := if_pos hit
    have loc : u.getReg .x24 = markAddr l i := dest.trans (by rw [ptr,if_pos hit])
    have valid (p : Word) (hp : p.toNat = 0 ∨ p.toNat = 8 ∨ p.toNat = 16) :
        accessValid (u.getReg .x24 + p) 8 = true := by
      have := buf_range l
      have align : buf l % 8 = 0 := by cases l <;> decide
      rw [loc]
      apply accessValid_of_nat <;> rw [mark_nat l hi _ (by omega)] <;> (try unfold MEMORY_BYTES) <;> omega
    have ok : store.res.obligs u := by
      simp only [Result.obligs,store.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
      exact ⟨valid _ (by decide),valid _ (by decide),valid _ (by decide)⟩
    have r := symRun_reloc store rfl atStore u upc ok
    let t := store.res.st.toState u (store.res.pc.eval u + (markPC l + 4 - 4096))
    have ut : Steps Signer.image u 4 4 t := r
    have mem (a : Word) : t.getMem a =
        if a = u.getReg .x24 + 16 then s.getReg .x15 else
        if a = u.getReg .x24 + 8 then s.getReg .x14 else
        if a = u.getReg .x24 + 0 then s.getReg .x13 else s.getMem a := rfl
    simp only [loc,add_zero] at mem
    have a0 : (markAddr l i).toNat = buf l + 24*i := by simpa using mark_nat l hi 0 (by decide)
    have a8 : (markAddr l i + 8).toNat = buf l + 24*i + 8 := mark_nat l hi _ (by decide)
    have a16 : (markAddr l i + 16).toNat = buf l + 24*i + 16 := mark_nat l hi _ (by decide)
    rw [saveCost,if_pos hit]
    refine ⟨t,su.trans ut,bv_reloc_off _ 4 4112 20 rfl,
      SymState.regsPreserved (st := store.res.st) rfl u _,?_,?_,?_⟩
    · change u.getReg .x24 + 24 = _
      rw [loc,ptr,if_pos hit,markAddr,markAddr,Nat.mul_succ,← Nat.add_assoc]
      exact bv_ofNat_add _ _
    · intro _
      rw [mem,mem,mem,if_neg (ne_of_apply_ne BitVec.toNat (by omega)),
        if_neg (ne_of_apply_ne BitVec.toNat (by omega)),if_pos rfl,
        if_neg (ne_of_apply_ne BitVec.toNat (by omega)),if_pos rfl,if_pos rfl]
      exact ⟨rfl,rfl,rfl⟩
    · intro a away
      have := away hit
      rw [mem,if_neg (ne_of_apply_ne BitVec.toNat (by omega)),
        if_neg (ne_of_apply_ne BitVec.toNat (by omega)),if_neg (ne_of_apply_ne BitVec.toNat (by omega))]
  · rw [saveCost,if_neg hit]
    refine ⟨u,su,if_neg hit,fun _ _ => rfl,dest.trans ?_,fun h => (hit h).elim,fun _ _ => rfl⟩
    rw [ptr,ptr,if_neg hit,if_neg hit]

theorem mark (e : AtMark l s flag d k) (hd : d < chains l) (hk : k ≤ rounds l) :
    ∃ t, Steps Signer.image s (saveCost flag + 1) (saveCost flag + 1) t ∧
      t.pc = (if k = rounds l then endpointPC l else markPC l + 24) ∧
      RegsPreserved [.x24] s t ∧ t.getReg .x24 = ptr l flag (slot l d k + 1) ∧
      Saved l flag s t (slot l d k) := by
  obtain ⟨u,r,pc,regs,dest,effect⟩ := save e.pc e.delta e.dest (slot_lt hd hk)
  let t := u.setPC (if k = rounds l then endpointPC l else markPC l + 24)
  let off : BitVec 13 := if layer l = 1 then 308 else 288
  have op : fetch Signer.image u = some (.base (.BEQ .x29 .x23 off)) := by
    have f := CodeAt.fetch_at (stores_at l) 5 (if layer l = 1 then 0x137e8a63 else 0x137e8063)
      (by cases l <;> rfl) u pc
    cases l <;> exact f.trans rfl
  have take : ordinaryStep u (.base (.BEQ .x29 .x23 off)) = some t := by
    have step := (regs .x29 (by decide)).trans e.step
    have stop : u.getReg .x23 = BitVec.ofNat 64 (rounds l) := (regs _ (by decide)).trans e.stop
    have cmp : BitVec.ofNat 64 k = BitVec.ofNat 64 (rounds l) ↔ k = rounds l := by
      have b : rounds l ≤ 53 := by cases l <;> decide
      rw [← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,
      step,stop,pc,beq_iff_eq,cmp,t]
    split <;> cases l <;> rfl
  have ut : Steps Signer.image u 1 1 t := .step op take (.refl _)
  exact ⟨t,r.trans ut,rfl,fun x hx => MachineState.getReg_setPC.trans (regs x hx),
    dest,effect.value,effect.frame⟩

#print axioms mark

end Alias29.U2752.LowerLeaf
