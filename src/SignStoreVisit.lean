import SignStoreBounds

/-! Paid visit stores on the two sides of the decoder call, checked
against the signer image. The decoder runs between the blocks. -/
namespace Alias29.U2752.Signer.Scan.Stores
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1100000

def saveCode : List (BitVec 32) := [0x05213023, 0x05313423, 0x05413823]
def payCode : List (BitVec 32) :=
  [0x01913023, 0x00813303, 0x00130313, 0x00613423, 0x000013b7, 0x00070337,
   0x0083b783, 0x00f33023, 0x0103b783, 0x00f33423, 0x2e8000ef]
def profileCode : List (BitVec 32) :=
  [0x82013303, 0x3c033313, 0x00134313, 0x83013383, 0x1383b393, 0x0013c393,
   0x00139393, 0x00736333, 0x02613823, 0x00071337, 0x0e030313, 0x02613c23,
   0x7200006f]

abbrev save.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [(⟨(some (.reg .x2)), 80#64⟩, (.reg .x20)), (⟨(some (.reg .x2)), 72#64⟩, (.reg .x19)), (⟨(some (.reg .x2)), 64#64⟩, (.reg .x18))], [.valid ⟨(some (.reg .x2)), 80#64⟩ 8, .valid ⟨(some (.reg .x2)), 72#64⟩ 8, .valid ⟨(some (.reg .x2)), 64#64⟩ 8]⟩, (.c 0x13cc#64), .fuel, 3, 3⟩
theorem save : (symRun {} saveCode 0x13c0#64 3) = some save.res := by rfl
abbrev pay.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 0x1010#64))
  ⟨⟨{ RegFile.init with r1 := (.c 0x13f8#64), r6 := (.c 0x70000#64), r7 := (.c 0x1000#64), r15 := e0 }, [(⟨none, 0x70008#64⟩, e0), (⟨none, 0x70000#64⟩, (.ld (.c 0x1008#64))), (⟨(some (.reg .x2)), 8#64⟩, (.bin .add (.ld (.bin .add (.reg .x2) (.c 8#64))) (.c 1#64))), (⟨(some (.reg .x2)), 0#64⟩, (.reg .x25))], [.ne ⟨none, 0x1010#64⟩ ⟨(some (.reg .x2)), 0#64⟩, .ne ⟨none, 0x1010#64⟩ ⟨(some (.reg .x2)), 8#64⟩, .ne ⟨none, 0x1008#64⟩ ⟨(some (.reg .x2)), 0#64⟩, .ne ⟨none, 0x1008#64⟩ ⟨(some (.reg .x2)), 8#64⟩, .valid ⟨(some (.reg .x2)), 8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0#64⟩ 8]⟩, (.c 0x16dc#64), .jump, 11, 11⟩
theorem pay : (symRun { noAlias := true } payCode 0x13cc#64 11) = some pay.res := by rfl
abbrev profile.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x2) (.c 0xfffffffffffff830#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .sltu e1 (.c 0x138#64))
  let e3 : E := (.bin .xor e2 (.c 1#64))
  let e4 : E := (.bin .sll e3 (.c 1#64))
  ⟨⟨{ RegFile.init with r6 := (.c 0x710e0#64), r7 := e4 }, [(⟨(some (.reg .x2)), 56#64⟩, (.c 0x710e0#64)), (⟨(some (.reg .x2)), 48#64⟩, (.bin .or (.bin .xor (.bin .sltu (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffff820#64))) (.c 0x3c0#64)) (.c 1#64)) e4))], [.valid ⟨(some (.reg .x2)), 56#64⟩ 8, .valid ⟨(some (.reg .x2)), 48#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffff830#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffff820#64⟩ 8]⟩, (.c 0x1b48#64), .jump, 13, 13⟩
theorem profile : (symRun {} profileCode 0x13f8#64 13) = some profile.res := by rfl

private theorem code_at : CodeAt image 0x13c0 (saveCode ++ payCode ++ profileCode) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {s : MachineState}

theorem save_run (pc : s.pc = 0x13c0) (base : s.getReg .x2 = 0x18d0) :
    Steps image s 3 3 (save.res.toState s) ∧ Keeps s (save.res.toState s) := by
  have code : CodeAt image 0x13c0 saveCode := CodeAt.sub code_at 0 3 (by decide)
  refine ⟨symRun_sound save code s pc ?_, ?_⟩
  · simp only [Result.obligs, save.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]
    decide
  · intro p hp
    apply Result.toState_getMem_frame
    simp only [save.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl) <;> simp only [Addr.eval, E.eval, base] <;>
      rintro rfl <;> exact absurd hp.bounds (by decide)

theorem pay_run (pc : s.pc = 0x13cc) (base : s.getReg .x2 = 0x18d0) :
    Steps image s 11 11 (pay.res.toState s) ∧ Keeps s (pay.res.toState s) := by
  have code : CodeAt image 0x13cc payCode := CodeAt.sub code_at 3 11 (by decide)
  refine ⟨symRun_sound pay code s pc ?_, ?_⟩
  · simp only [Result.obligs, pay.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]
    decide
  · intro p hp
    apply Result.toState_getMem_frame
    simp only [pay.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl|rfl) <;> simp only [Addr.eval, E.eval, base] <;>
      rintro rfl <;> exact absurd hp.bounds (by decide)

theorem profile_run (pc : s.pc = 0x13f8) (base : s.getReg .x2 = 0x18d0) :
    Steps image s 13 13 (profile.res.toState s) ∧ Keeps s (profile.res.toState s) := by
  have code : CodeAt image 0x13f8 profileCode := CodeAt.sub code_at 14 13 (by decide)
  refine ⟨symRun_sound profile code s pc ?_, ?_⟩
  · simp only [Result.obligs, profile.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]
    decide
  · intro p hp
    apply Result.toState_getMem_frame
    simp only [profile.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl) <;> simp only [Addr.eval, E.eval, base] <;>
      rintro rfl <;> exact absurd hp.bounds (by decide)

/-- Both history pointers and mask, updated counters and the copied
salt are available at decoder entry. No assumptions on their values. -/
theorem enter_decode (pc : s.pc = 0x13c0) (base : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps image s 14 14 t ∧ Keeps s t ∧ t.pc = 0x16dc ∧ t.getReg .x1 = 0x13f8 ∧ t.getReg .x2 = 0x18d0 ∧
      t.getMem 0x1910 = s.getReg .x18 ∧ t.getMem 0x1918 = s.getReg .x19 ∧
      t.getMem 0x1920 = s.getReg .x20 ∧ t.getMem 0x18d0 = s.getReg .x25 ∧
      t.getMem 0x18d8 = s.getMem 0x18d8 + 1 ∧
      t.getMem 0x70000 = s.getMem 4104 ∧ t.getMem 0x70008 = s.getMem 4112 := by
  obtain ⟨r, h⟩ := save_run pc base
  obtain ⟨q, g⟩ := pay_run (s := save.res.toState s) rfl base
  refine ⟨_, r.trans q, h.trans g, rfl, rfl, base, ?_⟩
  simp only [Result.toState_getMem, Result.toState_getReg, save.res, pay.res,
    memEval, Addr.eval, E.eval, RegFile.get, RegFile.init, BinOp.eval, base]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The two failure handlers each perform one SB. The address premise
is the pointer recovered from the saved x18 or x19 slot. -/
theorem failure_store (x y : Word) (hx : x.toNat < 412) (hy : y.toNat < 512)
    (site : (s.pc = 0x1434 ∧ s.getReg .x6 = 0x58000 + x) ∨
      (s.pc = 0x144c ∧ s.getReg .x6 = 0x59000 + (x <<< (6 : Nat)) + (y >>> (3 : Nat)))) :
    ∃ t, Steps image s 1 1 t ∧ Keeps s t ∧ t.pc = s.pc + 4 := by
  have op : fetch image s = some (.base (.SB .x6 .x7 0)) := by
    rcases site with ⟨pc,_⟩|⟨pc,_⟩
    · have code : CodeAt image 0x1434 [0x00730023] :=
        CodeAt.of_take (by decide) (by decide) (by decide) rfl
      exact (code.fetch s pc).trans rfl
    · have code : CodeAt image 0x144c [0x00730023] :=
        CodeAt.of_take (by decide) (by decide) (by decide) rfl
      exact (code.fetch s pc).trans rfl
  have area : Area (s.getReg .x6) 1 := by
    rcases site with ⟨_,addr⟩|⟨_,addr⟩
    · rw [addr]; exact (history x y hx hy).1
    · rw [addr]; exact (history x y hx hy).2
  have valid : accessValid (s.getReg .x6) 1 = true := by
    have bound := area.fits.1
    simp [accessValid, rangeValid, MEMORY_BYTES]
    omega
  let t := (StoreKind.b.write s (s.getReg .x6) (s.getReg .x7)).setPC (s.pc+4)
  have step : ordinaryStep s (.base (.SB .x6 .x7 0)) = some t := by
    rw [classify_sound (m := .store .b .x6 .x7 0) rfl, Micro.exec,
      show s.getReg .x6 + 0 = s.getReg .x6 from BitVec.add_zero _, StoreKind.width, if_pos valid]
  exact ⟨t, .step op step (.refl _), area.keeps s _ .b, rfl⟩

/-- A visit may contain arbitrary loads, arithmetic and branches.
Checking destinations at the actual prefixes suffices between HASH calls. -/
theorem steps {t : MachineState} {k c : Nat} (run : Steps image s k c t)
    (check : ∀ u i a b, a < k → Steps image s a b u → fetch image u = some i →
      ∃ m, classify i = some m ∧ Checked u m) : Keeps s t := by
  induction run with
  | refl => exact .refl _
  | @step s u v i k c hf hs _ ih =>
    obtain ⟨m, desc, ok⟩ := check s i 0 0 (by omega) (.refl _) hf
    apply (ordinary desc ok hs).trans
    apply ih
    intro w j a b lt path fetch
    exact check w j (a+1) (instructionCycles i+b) (by omega) (.step hf hs path) fetch

#print axioms steps
#print axioms failure_store
#print axioms enter_decode
#print axioms save_run
#print axioms pay_run
#print axioms profile_run
end Alias29.U2752.Signer.Scan.Stores
