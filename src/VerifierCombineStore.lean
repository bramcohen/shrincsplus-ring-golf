import SymIrAbbrev2752
import VerifierImageCode
import VerifierCombineWords

namespace Alias29.U2752.Verifier.Combine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

set_option maxHeartbeats 800000
set_option maxRecDepth 6000

section
def part (i n : Nat) := (combine.drop i).take n

abbrev test64.res : Result :=
  ⟨⟨{ RegFile.init with r5 := (eC 64) }, [], []⟩, (.ite .ltu (eR .x21) (eC 64) (eC 0x102c) (eC 0x1008)), .branch, 2, 2⟩
theorem test64 : (symRun {} (part 0 2) 4096 2) = some test64.res := by rfl
abbrev bodyWide.res : Result :=
  let e0 := (bS (eC 128) (eR .x21))
  let e1 := (bS (eR .x21) (eR .x5))
  let e2 := (bL (eR .x17) e1)
  ⟨⟨{ RegFile.init with r6 := e0, r7 := e2, r24 := (bO (bR (bL (eR .x24) e0) e0) e2), r25 := (bR (eR .x17) e0) }, [], []⟩, (eC 0x1050), .jump, 9, 9⟩
theorem bodyWide : (symRun {} (part 2 9) 4096 9) = some bodyWide.res := by rfl
abbrev test0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .eq (.reg .x21) (.c 0#64) (.c 0x1020#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem test0 : (symRun {} (part 11 1) 4096 1) = some test0.res := by rfl
abbrev bodyTop.res : Result :=
  let e0 := (bL (eR .x17) (eC 62))
  ⟨⟨{ RegFile.init with r6 := e0, r23 := (bO (bR (bL (eR .x23) (eC 2)) (eC 2)) e0), r24 := (bR (eR .x17) (eC 2)), r25 := (eC 0) }, [], []⟩, (eC 0x1028), .jump, 7, 7⟩
theorem bodyTop : (symRun {} (part 12 7) 4096 7) = some bodyTop.res := by rfl
abbrev bodyNonce.res : Result :=
  ⟨⟨{ RegFile.init with r23 := (eR .x17), r24 := (eC 0), r25 := (eC 0) }, [], []⟩, (eC 0x100c), .fuel, 3, 3⟩
theorem bodyNonce : (symRun {} (part 19 3) 4096 3) = some bodyNonce.res := by rfl
abbrev stores.res : Result :=
  ⟨⟨{ RegFile.init with r12 := (bA (eR .x12) (eC 32)), r13 := (bA (eR .x13) (eC 32)) }, [((mA .x13 24), (eR .x22)), ((mA .x13 16), (eR .x25)), ((mA .x13 8), (eR .x24)), ((mA .x13 0), (eR .x23))], [.valid (mA .x13 24) 8, .valid (mA .x13 16) 8, .valid (mA .x13 8) 8, .valid (mA .x13 0) 8]⟩, (eC 0x1018), .fuel, 6, 6⟩
theorem stores : (symRun {} (part 22 6) 4096 6) = some stores.res := by rfl

def width (s : MachineState) := (s.getReg .x21).toNat

def field (s : MachineState) :=
  value (width s) (s.getReg .x23) (s.getReg .x24) (s.getReg .x17)

def beforeStores (n : Nat) := if n = 0 then 6 else if n = 62 then 10 else 11

def scratch : List Reg := [.x5,.x6,.x7,.x23,.x24,.x25]

structure Prepared (s u : MachineState) : Prop where
  pc : u.pc = s.pc + 88
  result : limbs (u.getReg .x23) (u.getReg .x24) (u.getReg .x25) = field s
  regs : RegsPreserved scratch s u
  mem : u.mem = s.mem

variable {im : Image} {s : MachineState}

private def tested (s : MachineState) (off : Word) :=
  test64.res.st.toState s (s.pc + off)

private theorem dispatch (hc : CodeAt im s.pc combine) :
    Steps im s 2 2 (tested s (if width s < 64 then 44 else 8)) := by
  have start : CodeAt im s.pc (part 0 2) := by
    have h := CodeAt.sub hc 0 2 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at h
    exact h
  have run := symRun_reloc test64 rfl start s rfl trivial
  have pc : test64.res.pc.eval s = if width s < 64 then 4140 else 4104 := by
    change (if (s.getReg .x21).ult (64 : Word) then 4140 else 4104) = _
    simp only [BitVec.ult, decide_eq_true_eq]
    rfl
  rw [pc] at run
  split <;> rename_i h
  · rw [if_pos h, bv_reloc_eq _ 4140 44 rfl] at run
    exact run
  · rw [if_neg h, bv_reloc_eq _ 4104 8 rfl] at run
    exact run

private theorem small (hc : CodeAt im s.pc combine) (hs : width s < 64) :
    Steps im s 3 3 (test0.res.st.toState (tested s 44)
      (s.pc + if width s = 0 then 76 else 48)) := by
  have first := dispatch hc
  rw [if_pos hs] at first
  have run := symRun_reloc test0 rfl (CodeAt.sub hc 11 1 (by decide)) (tested s 44) rfl trivial
  have pc : test0.res.pc.eval (tested s 44) = if width s = 0 then 4128 else 4100 := by
    change (if s.getReg .x21 == (0 : Word) then 4128 else 4100) = _
    simp only [beq_iff_eq, ← BitVec.toNat_inj]
    rfl
  rw [pc] at run
  split <;> rename_i h
  · rw [if_pos h, bv_reloc_off _ _ _ 76 rfl] at run
    exact first.trans run
  · rw [if_neg h, bv_reloc_off _ _ _ 48 rfl] at run
    exact first.trans run

/-- Execute the prefix ending just before the first SD. -/
theorem prepare (hc : CodeAt im s.pc combine) (hw : Width (width s)) :
    ∃ u, Steps im s (beforeStores (width s)) (beforeStores (width s)) u ∧ Prepared s u := by
  rcases hw with h | h | ⟨h, bound⟩
  · have first := small hc (by omega)
    rw [if_pos h] at first
    let t := test0.res.st.toState (tested s 44) (s.pc + 76)
    have run := symRun_reloc bodyNonce rfl (CodeAt.sub hc 19 3 (by decide)) t rfl trivial
    rw [h]
    refine ⟨_, first.trans run, bv_reloc_off _ _ 4108 _ rfl, ?_, ?_, rfl⟩
    · rw [field, h]
      exact nonce (s.getReg .x23) (s.getReg .x24) (s.getReg .x17)
    · intro r hr
      cases r <;> first | exact absurd hr (by decide) | rfl
  · have first := small hc (by omega)
    rw [if_neg (by omega : width s ≠ 0)] at first
    let t := test0.res.st.toState (tested s 44) (s.pc + 48)
    have run := symRun_reloc bodyTop rfl (CodeAt.sub hc 12 7 (by decide)) t rfl trivial
    rw [h]
    refine ⟨_, first.trans run, bv_reloc_off _ _ 4136 _ rfl, ?_, ?_, rfl⟩
    · rw [field, h]
      exact top (s.getReg .x23) (s.getReg .x24) (s.getReg .x17)
    · intro r hr
      cases r <;> first | exact absurd hr (by decide) | rfl
  · have first := dispatch hc
    rw [if_neg (by omega : ¬ width s < 64)] at first
    have run := symRun_reloc bodyWide rfl (CodeAt.sub hc 2 9 (by decide)) (tested s 8) rfl trivial
    rw [beforeStores, if_neg (by omega : width s ≠ 0), if_neg (by omega : width s ≠ 62)]
    refine ⟨_, first.trans run, bv_reloc_off _ _ 4176 _ rfl, ?_, ?_, rfl⟩
    · exact wide (s.getReg .x23) (s.getReg .x24) (s.getReg .x17) (s.getReg .x21) h bound
    · intro r hr
      cases r <;> first | exact absurd hr (by decide) | rfl
end

structure Space (p : Word) : Prop where
  aligned : p.toNat % 8 = 0
  fits : p.toNat + 32 ≤ MEMORY_BYTES

private theorem Space.valid {p : Word} (h : Space p) (off : Word)
    (hi : off.toNat ≤ 24) (al : off.toNat % 8 = 0) : accessValid (p + off) 8 = true := by
  obtain ⟨align, room⟩ := h
  unfold MEMORY_BYTES at room
  simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq,
    BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : p.toNat + off.toNat < 2^64)]
  constructor <;> omega

def cost (n : Nat) := beforeStores n + 6

theorem cost_eq (n : Nat) : cost n = if n = 0 then 12 else if n = 62 then 16 else 17 := by
  unfold cost beforeStores
  split_ifs <;> rfl

def record (t : MachineState) (p : Word) :=
  limbs (t.getMem p) (t.getMem (p+8)) (t.getMem (p+16))

structure Done (s t : MachineState) : Prop where
  pc : t.pc = s.pc + 112
  descriptor : t.getReg .x12 = s.getReg .x12 + 32
  output : t.getReg .x13 = s.getReg .x13 + 32
  result : record t (s.getReg .x13) = field s
  modulus : t.getMem (s.getReg .x13 + 24) = s.getReg .x22
  regs : RegsPreserved ([.x12,.x13] ++ scratch) s t
  frame : ∀ p : Word, p.toNat < (s.getReg .x13).toNat ∨ (s.getReg .x13).toNat + 32 ≤ p.toNat →
    t.getMem p = s.getMem p

variable {im : Image} {s t u : MachineState}

theorem Done.words (d : Done s t) :
    let p := s.getReg .x13
    (t.getMem p).toNat = field s % 2^64 ∧
    (t.getMem (p+8)).toNat = field s / 2^64 % 2^64 ∧
    (t.getMem (p+16)).toNat = field s / 2^128 :=
  readback d.result

private theorem inside (u : MachineState) (pc off : Word) :
    (stores.res.st.toState u pc).getMem (u.getReg .x13 + off) =
      if off = 24 then u.getReg .x22 else if off = 16 then u.getReg .x25
      else if off = 8 then u.getReg .x24 else if off = 0 then u.getReg .x23
      else u.getMem (u.getReg .x13 + off) := by
  simp only [SymState.toState_getMem, stores.res, memEval, Addr.eval, E.eval, BitVec.add_right_inj]
  rfl

private theorem outside (h : Space (u.getReg .x13)) (pc p : Word)
    (hp : p.toNat < (u.getReg .x13).toNat ∨ (u.getReg .x13).toNat + 32 ≤ p.toNat) :
    (stores.res.st.toState u pc).getMem p = u.getMem p := by
  have bound := h.fits
  unfold MEMORY_BYTES at bound
  have ne (off : Word) (ho : off.toNat < 32) : p ≠ u.getReg .x13 + off := by
    intro eq
    rw [eq, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] at hp
    omega
  change (if p = u.getReg .x13 + 24 then u.getReg .x22
    else if p = u.getReg .x13 + 16 then u.getReg .x25
    else if p = u.getReg .x13 + 8 then u.getReg .x24
    else if p = u.getReg .x13 + 0 then u.getReg .x23 else u.getMem p) = _
  rw [if_neg (ne 24 (by decide)), if_neg (ne 16 (by decide)), if_neg (ne 8 (by decide)),
    if_neg (ne 0 (by decide))]

/-- The actual combine instructions up to, and excluding, the loop's
back edge. Neither the high digit nor the two loaded words need bounds. -/
theorem run (hc : CodeAt im s.pc combine) (hw : Width (width s)) (out : Space (s.getReg .x13)) :
    ∃ t, Steps im s (cost (width s)) (cost (width s)) t ∧ Done s t := by
  obtain ⟨u, first, a⟩ := prepare hc hw
  have ptr := a.regs .x13 (by decide)
  have space : Space (u.getReg .x13) := ptr.symm ▸ out
  have ok : stores.res.obligs u := by
    simp only [Result.obligs, stores.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals exact space.valid _ (by decide) (by decide)
  have tail := symRun_reloc stores rfl (CodeAt.sub hc 22 6 (by decide)) u a.pc ok
  refine ⟨_, first.trans tail, bv_reloc_off _ _ 4120 _ rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg (· + 32) (a.regs .x12 (by decide))
  · exact congrArg (· + 32) ptr
  · rw [record, ← ptr, ← a.result]
    have w (pc : Word) : (stores.res.st.toState u pc).getMem (u.getReg .x13) = u.getReg .x23 := by
      have z := inside u pc 0#64
      rw [BitVec.add_zero] at z
      exact z
    rw [w, inside, inside]
    rfl
  · rw [← ptr, inside]
    exact a.regs .x22 (by decide)
  · have last (pc : Word) : RegsPreserved [.x12,.x13] u (stores.res.st.toState u pc) :=
      SymState.regsPreserved rfl _ _
    exact a.regs.trans (last _) (fun _ h => List.mem_append_right _ h)
      (fun _ h => List.mem_append_left _ h)
  · intro p hp
    rw [← ptr] at hp
    rw [outside space _ _ hp, MachineState.getMem, a.mem]
    rfl

end Alias29.U2752.Verifier.Combine
