import SignPackProfile

/-! The signer uses the same three instructions to clear 344 signature
words and 26 accumulator words before inserting the first path digit. -/
namespace Alias29.U2752.Signer.PackPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u : MachineState} {pc : Word} {n : Nat}

def loop : List (BitVec 32) := [0x0005b023, 0x00858593, 0xfec59ce3]

theorem sig_at : CodeAt program 0x6248 loop :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem acc_at : CodeAt program 0x6260 loop :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev zero.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x11) (.c 8#64))
  ⟨⟨{ RegFile.init with r11 := e0 }, [(⟨(some (.reg .x11)), 0#64⟩, (.c 0#64))], [.valid ⟨(some (.reg .x11)), 0#64⟩ 8]⟩, (.ite .ne e0 (.reg .x12) (.c 0x1000#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem zero : (symRun {} loop 4096 3) = some zero.res := by rfl

def cursor (s : MachineState) := s.getReg .x11
def limit (s : MachineState) := s.getReg .x12

structure Region (s : MachineState) (n : Nat) : Prop where
  aligned : (cursor s).toNat % 8 = 0
  distance : (cursor s).toNat + 8*n = (limit s).toNat
  bound : (limit s).toNat ≤ MEMORY_BYTES

def reset (s : MachineState) (t : MachineState) (a : Word) :=
  t.getMem a = if a.toNat % 8 = 0 ∧ (cursor s).toNat ≤ a.toNat ∧ a.toNat < (limit s).toNat
    then 0 else s.getMem a

structure Cleared (s t : MachineState) : Prop where
  regs : RegsPreserved [.x11] s t
  finish : cursor t = limit s
  mem : ∀ a, reset s t a

def next (s : MachineState) (pc : Word) := zero.res.st.toState s pc

theorem nextRegs (s : MachineState) (pc : Word) :
    RegsPreserved [.x11] s (next s pc) := SymState.regsPreserved rfl s _

theorem nextMem (s : MachineState) (pc a : Word) :
    (next s pc).getMem a = if a = cursor s then 0 else s.getMem a := by
  simp only [next, SymState.toState_getMem, zero.res, memEval_cons, memEval_nil,
    Addr.eval, E.eval, BitVec.add_zero]
  rfl

theorem Region.inc (h : Region s (n+1)) :
    (cursor s + 8).toNat = (cursor s).toNat + 8 := by
  obtain ⟨_,d,b⟩ := h
  have small : MEMORY_BYTES < 2^64 := by decide
  have c : (8 : Word).toNat = 8 := rfl
  rw [BitVec.toNat_add_of_lt (by omega), c]

theorem Region.step (h : Region s (n+1)) (here : CodeAt program pc loop) (p : s.pc = pc) :
    Steps program s 3 3 (next s (if n = 0 then pc + 12 else pc)) := by
  have valid : zero.res.obligs s := by
    change accessValid (s.getReg .x11 + 0#64) 8 = true
    rw [BitVec.add_zero]
    apply accessValid_of_nat _ _ _ h.aligned
    have := h.distance
    have := h.bound
    omega
  have run := symRun_reloc zero rfl here s p valid
  have tgt : zero.res.pc.eval s =
      if cursor s + 8 ≠ limit s then 4096 else 4108 := by
    simp only [zero.res, E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne]
    rfl
  rw [tgt] at run
  have d := h.distance
  have inc := h.inc
  by_cases short : n = 0
  · have eq : cursor s + 8 = limit s := BitVec.eq_of_toNat_eq (by omega)
    rw [if_neg (not_not.mpr eq), bv_reloc_eq _ _ 12 (by decide)] at run
    rw [if_pos short]
    exact run
  · have ne : cursor s + 8 ≠ limit s := by intro e; rw [e] at inc; omega
    rw [if_pos ne, bv_reloc_eq _ _ 0#64 (by decide), BitVec.add_zero] at run
    rw [if_neg short]
    exact run

theorem Region.after (h : Region s (n+1)) (pc : Word) : Region (next s pc) n := by
  have e : cursor (next s pc) = cursor s + 8 := rfl
  have l : limit (next s pc) = limit s := rfl
  have d := h.distance
  have a := h.aligned
  have b := h.bound
  constructor <;> simp only [e,l,h.inc] <;> omega

theorem Region.prepend (h : Region s (n+1)) (tail : Cleared (next s pc) t) : Cleared s t := by
  refine ⟨fun r hr => (tail.regs r hr).trans (nextRegs s pc r hr),tail.finish,?_⟩
  intro a
  have out := tail.mem a
  have e : cursor (next s pc) = cursor s + 8 := rfl
  have l : limit (next s pc) = limit s := rfl
  rw [reset, e, l, h.inc, nextMem] at out
  rw [reset, out]
  have d := h.distance
  have al := h.aligned
  by_cases ha : a = cursor s
  · subst a
    rw [if_neg (by omega), if_pos rfl, if_pos (by omega)]
  · have ne : a.toNat ≠ (cursor s).toNat := fun eq => ha (BitVec.eq_of_toNat_eq eq)
    rw [if_neg ha]
    split_ifs <;> first | rfl | omega

theorem Region.clear (h : Region s (n+1)) (here : CodeAt program pc loop) (p : s.pc = pc) :
    ∃ t, Steps program s (3*(n+1)) (3*(n+1)) t ∧ t.pc = pc+12 ∧ Cleared s t := by
  induction n generalizing s with
  | zero =>
    have run := h.step here p
    rw [if_pos rfl] at run
    have last := h.after (pc+12)
    refine ⟨_,run,rfl,h.prepend (pc := pc+12) ⟨RegsPreserved.refl _ _, ?_, ?_⟩⟩
    · apply BitVec.eq_of_toNat_eq
      simpa using last.distance
    · intro a
      have := last.distance
      rw [reset, if_neg (by omega)]
  | succ n ih =>
    have run := h.step here p
    rw [if_neg (Nat.succ_ne_zero _)] at run
    obtain ⟨t,tail,ep,clr⟩ := ih (h.after pc) rfl
    exact ⟨_,(run.trans tail).of_eq (by omega) (by omega),ep,h.prepend clr⟩

#print axioms Region.clear
end Alias29.U2752.Signer.PackPrefix
