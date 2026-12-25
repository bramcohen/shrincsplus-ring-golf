import PathMergeCode

/-! Run the two straight-line parts at a supplied code address.
Only bytes 4096 through 4191 are used as scratch space. -/

namespace Alias29.U2752.PathMerge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

variable {im : Image} {base : Word} {s : MachineState} {p : Pair}

def ready (s : MachineState) (base : Word) :=
  pre.res.st.toState s (base + 68#64)

def reply (s : MachineState) (base : Word) (a : BitVec 256) :=
  writeHash (ready s base) a

def reduced (s : MachineState) (base : Word) (a : BitVec 256) :=
  post.res.st.toState (reply s base a) (base + 112#64)

def returned (s : MachineState) (base : Word) (a : BitVec 256) :=
  (reduced s base a).setPC ((reduced s base a).getReg .x1 &&& ~~~1#64)

/-- The 17 ordinary steps place exactly eight words at the hash source. -/
theorem prepare_steps (hc : CodeAt im base code) (pc : s.pc = base) (args : Args s p) :
    Steps im s 17 17 (ready s base) ∧
    fetch im (ready s base) = some (.base .ECALL) ∧
    (ready s base).getReg .x5 = 0 ∧ hashArgumentsValid (ready s base) = true ∧
    hashInput (ready s base) = p.query := by
  have sub : CodeAt im base prepare := by
    have u := CodeAt.sub hc 0 17 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at u
    exact u
  have run := symRun_reloc pre rfl sub s pc True.intro
  rw [show pre.res.pc.eval s = 0x1000#64 + 68#64 by rfl, bv_reloc_pc0] at run
  refine ⟨run, (CodeAt.fetch_at hc 17 0x73#32 rfl _ rfl).trans decode_ecall, rfl,
    hashArgumentsValid_of _ 4096 4160 1 rfl rfl rfl le_rfl (by decide) (by decide) (by decide)
      (by decide), ?_⟩
  apply hashInput_eq_mkQuery _ 4096 1 le_rfl _ rfl rfl (by decide) (by decide)
  intro j hj
  have hdr := header_word s p args
  obtain ⟨_, w1, w2, w3, _, w4, w5, _⟩ := args
  interval_cases j
  exacts [hdr, w1, w2, w3, w4, w5, rfl, rfl]

/-- The reduction has one REMU. The last step is the actual JALR return. -/
theorem reduce_steps (hc : CodeAt im base code) (s : MachineState) (a : BitVec 256) :
    Steps im (reply s base a) 11 14 (returned s base a) := by
  have sub : CodeAt im (base + 72#64) reduce := CodeAt.sub hc 18 10 (by decide)
  have pc : (reply s base a).pc = base + 72#64 := by
    change base + 68#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have ptr : (reply s base a).getReg .x12 = 4160#64 := rfl
  have ok : post.res.obligs (reply s base a) := by
    simp only [Result.obligs, post.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ptr]
    decide
  have run := symRun_reloc post rfl sub _ pc ok
  rw [show post.res.pc.eval (reply s base a) = 4136#64 by rfl,
    bv_reloc_off base 72#64 4136#64 112#64 (by decide)] at run
  exact run.trans (Steps.of_ret hc 28 rfl _ rfl)

theorem result (s : MachineState) (base : Word) (a : BitVec 256) :
    let t := returned s base a
    t.pc = s.getReg .x1 &&& ~~~1#64 ∧
    (t.getReg .x11 ++ t.getReg .x10) = parent a ∧ t.getReg .x12 = 0#64 ∧
    RegsPreserved clobber s t := by
  have before : RegsPreserved clobber s (ready s base) :=
    SymState.regsPreserved rfl s _
  have after : RegsPreserved clobber (reply s base a) (reduced s base a) :=
    SymState.regsPreserved rfl _ _
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro r hr
  rw [returned, MachineState.getReg_setPC, after r hr, reply, writeHash,
    MachineState.getReg_setPC, MachineState.getReg_writeWords, before r hr]

theorem frame (s : MachineState) (base : Word) (a : BitVec 256)
    (w : Word) (hw : w.toNat < 4096 ∨ 4192 ≤ w.toNat) :
    (returned s base a).getMem w = s.getMem w := by
  have far (v : Word) (lo : 4096 ≤ v.toNat) (hi : v.toNat < 4192) : w ≠ v := by
    rintro rfl
    omega
  rw [returned, MachineState.getMem_setPC, reduced, SymState.memEq_of_nil rfl,
    reply, writeHash, MachineState.getMem_setPC, show (ready s base).getReg .x12 = 4160#64 by rfl]
  simp only [MachineState.writeWords]
  repeat' rw [MachineState.getMem_setMem_ne]
  · have keep (xs : SymMem) (bounds : ∀ p ∈ xs, 4096 ≤ (p.1.eval s).toNat ∧ (p.1.eval s).toNat < 4192) :
        memEval s xs w = s.getMem w := by
      induction xs with
      | nil => rfl
      | cons p xs ih =>
        obtain ⟨addr, val⟩ := p
        obtain ⟨lo, hi⟩ := bounds (addr, val) (by simp)
        rw [memEval, if_neg (far _ lo hi)]
        exact ih (fun p hp => bounds p (List.mem_cons_of_mem _ hp))
    apply keep
    simp [pre.res, Addr.eval]
  all_goals exact far _ (by decide) (by decide)

#print axioms prepare_steps
#print axioms reduce_steps
#print axioms result
#print axioms frame
end Alias29.U2752.PathMerge
