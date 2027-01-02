import SignPackDispatch

/-! End-to-end signer pack prefix for every profile. -/
namespace Alias29.U2752.Signer.PackPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u : MachineState} {pc : Word} {n : Nat}

/-- The schedule is emitted backwards, using the high radix and
width from the corresponding forward verifier path descriptor. -/
theorem pathRow : ∀ k : Fin 4, ∀ i : Fin 36,
    (radices k).getD (35-i.val) 0 = (Verifier.pathRow k.val).getD (4*i.val) 0 ∧
    (Verifier.pathRow k.val).getD (4*i.val+1) 0 = 16648 + 104*i.val ∧
    (Verifier.pathRow k.val).getD (4*i.val+2) 0 = 104 := by
  decide +kernel

/-- Carry an indexed memory invariant back to the common suffix. -/
theorem Effects.invariant {update : Update} {rs : List Nat} {m m' : Word → Word}
    (h : Effects update rs m m') (I : Nat → (Word → Word) → Prop)
    (pres : ∀ i r a b, update i r a b → I (i+1) a → I i b)
    (initial : I (144+rs.length) m) : I 144 m' := by
  induction rs generalizing m with
  | nil =>
    change m' = m at h
    rw [h]
    exact initial
  | cons r rs ih =>
    obtain ⟨mid,upd,rest⟩ := h
    exact ih rest (pres _ _ _ _ upd initial)

/-- The address and remaining width supplied at the next path call. -/
theorem Ready.arguments (h : Ready s (n+1)) (hn : n < 36) :
    0x70000 ≤ (s.getReg .x3).toNat ∧ (s.getReg .x3).toNat ≤ 0x710c8 ∧
    (s.getReg .x3).toNat % 8 = 0 ∧ (s.getReg .x6).toNat < 128 ∧
    (s.getReg .x6).toNat ≠ 64 ∧
    (s.getReg .x4).toNat = (17288 + 104*n) + (s.getReg .x6).toNat ∧
    640 ≤ 17288 + 104*n ∧ 17288 + 104*n + (s.getReg .x6).toNat ≤ 21032 := by
  have w : (s.getReg .x6).toNat = 104 := by rw [h.width]; rfl
  rw [h.field,h.offset,w,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 0x70d68 + 24*(n+1) < 2^64),
    Nat.mod_eq_of_lt (by omega : 17288 + 104*(n+1) < 2^64)]
  omega

theorem Ready.advance (h : Ready s (n+1)) (pos : t.getReg .x3 = s.getReg .x3 - 24)
    (remaining : t.getReg .x4 = s.getReg .x4 - s.getReg .x6)
    (tmp : t.getReg .x5 = s.getReg .x5) (width : t.getReg .x6 = s.getReg .x6)
    (endPtr : t.getReg .x8 = s.getReg .x8) : Ready t n := by
  refine ⟨?_,?_,tmp.trans h.temp,width.trans h.width,endPtr.trans h.limit⟩
  · rw [pos,h.field,Nat.mul_succ,← Nat.add_assoc,← bv_ofNat_add]
    exact BitVec.add_sub_cancel _ _
  · rw [remaining,h.offset,h.width,Nat.mul_succ,← Nat.add_assoc,← bv_ofNat_add]
    exact BitVec.add_sub_cancel _ _

/-- The core digit API suffices for a control and cost result. A
memory-aware caller uses a stronger `Digit update` directly. -/
theorem of_call (api : ∀ s : MachineState, s.pc = 0x68e4 →
    0x70000 ≤ (s.getReg .x3).toNat → (s.getReg .x3).toNat ≤ 0x710c8 →
    (s.getReg .x3).toNat % 8 = 0 → (s.getReg .x6).toNat < 128 →
    (s.getReg .x6).toNat ≠ 64 → 640 + (s.getReg .x6).toNat ≤ (s.getReg .x4).toNat →
    (s.getReg .x4).toNat ≤ 21032 → s.getReg .x5 = 0x72000 → s.getReg .x8 = 0x720d0 →
    (s.getReg .x31).toNat % 2 = 0 →
    ∃ t d c, Steps program s d c t ∧ d ≤ c ∧ c ≤ 432 ∧ t.getReg .x1 = s.getReg .x1 ∧
      (t.pc = 0x68dc ∨ (t.pc = s.getReg .x31 ∧ t.getReg .x3 = s.getReg .x3 - 24 ∧
        t.getReg .x4 = s.getReg .x4 - s.getReg .x6 ∧
        ∀ r : Reg, r ∈ [.x2,.x5,.x6,.x7,.x8,.x9,.x10,.x31] → t.getReg r = s.getReg r))) :
    Digit (fun _ _ _ _ => True) := by
  intro s n r here hn _ h _ even
  obtain ⟨lo,hi,al,lt,ne,pos,lower,upper⟩ := h.arguments hn
  obtain ⟨t,d,c,steps,dc,b,ret,res⟩ :=
    api s here lo hi al lt ne (by omega) (by omega) h.temp h.limit even
  refine ⟨t,d,c,steps,dc,b,ret,?_⟩
  rcases res with bad | ⟨pc,p,q,regs⟩
  · exact .inl bad
  · exact .inr ⟨pc,h.advance p q (regs _ (by decide)) (regs _ (by decide)) (regs _ (by decide)),
      regs _ (by decide),regs _ (by decide),regs _ (by decide),trivial⟩

def costBound (k : Fin 4) := 1124 + dispatchCost k + count k + 432*36

theorem cost_le : ∀ k : Fin 4, costBound k ≤ 16771 := by decide +kernel

theorem run {update : Update} (digit : Digit update) (p : s.pc = 0x621c)
    (k : Fin 4) (prof : s.getReg .x10 = BitVec.ofNat 64 k.val) :
    ∃ t d c, Steps program s d c t ∧ d ≤ c ∧ c ≤ costBound k ∧
      t.getReg .x1 = s.getReg .x1 ∧
      (t.pc = 0x68dc ∨
        (t.pc = 0x67fc ∧ Ready t 0 ∧ t.getReg .x2 = s.getReg .x2 ∧
          t.getReg .x10 = s.getReg .x10 ∧ Effects update (radices k) (clearedMem s) t.getMem)) := by
  obtain ⟨u,init,here,h,ret,keep,pr,mem⟩ := dispatch p k prof
  obtain ⟨t,d,c,tail,dc,b,out,rest⟩ := profile digit k here h
  rw [length_radices] at b
  refine ⟨_,_,_,init.trans tail,by omega,by unfold costBound; omega,out.trans ret,?_⟩
  rcases rest with bad | ⟨pc,rd,kp,pf,m⟩
  · exact .inl bad
  · rw [mem] at m
    exact .inr ⟨pc,rd,kp.trans keep,pf.trans pr,m⟩

end Alias29.U2752.Signer.PackPrefix
