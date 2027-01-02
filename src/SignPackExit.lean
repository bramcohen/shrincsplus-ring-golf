import SignPackHigh

/-! Packer status returns, the actual call, and the two terminal paths
in generators/sign_image_2752.py. A successful copy joins the low strip
and the high accumulator as a single 2752-byte little-endian result. -/
namespace Alias29.U2752.Signer.PackTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 1500000

def callCode : List (BitVec 32) := [0x03013503, 0xd75fe0ef]
def checkCode : List (BitVec 32) := [0x00051463, 0xebdf906f]
def exitCode : List (BitVec 32) := [0x00000513, 0x00100293, 0x00000073]

private theorem caller_at : CodeAt image 0x74a4 (callCode ++ checkCode ++ exitCode) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem call_at : CodeAt image 0x74a4 callCode := CodeAt.sub caller_at 0 2 (by decide)
private theorem check_at : CodeAt image 0x74ac checkCode := CodeAt.sub caller_at 2 2 (by decide)
private theorem exit_at : CodeAt image 0x74b4 exitCode := CodeAt.sub caller_at 4 3 (by decide)

abbrev call.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x74ac#64), r10 := (.ld (.bin .add (.reg .x2) (.c 48#64))) }, [], [.valid ⟨(some (.reg .x2)), 48#64⟩ 8]⟩, (.c 0x621c#64), .jump, 2, 2⟩
theorem call : (symRun {} callCode 0x74a4 2) = some call.res := by rfl
abbrev success.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 1#64), r10 := (.c 0#64) }, [], []⟩, (.c 0x74bc#64), .ecall, 2, 2⟩
theorem success : (symRun {} exitCode 0x74b4 3) = some success.res := by rfl

variable {s t : MachineState}

theorem enter (pc : s.pc = 0x74a4) (base : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = 0x621c ∧ t.getReg .x1 = 0x74ac ∧
      t.getReg .x10 = s.getMem 0x1900 ∧ t.mem = s.mem ∧ RegsPreserved [.x1,.x10] s t := by
  refine ⟨_, symRun_sound call call_at s pc ?_, rfl, rfl, ?_, rfl, ?_⟩
  · change accessValid (s.getReg .x2 + 48) 8 = true
    rw [base]
    decide
  · change s.getMem (s.getReg .x2 + 48) = _
    rw [base]
    rfl
  · intro r hr
    cases r <;> first | exact absurd hr (by decide) | rfl

def signature (s : MachineState) : Bytes 2752 :=
  readBuffer s 0x72000 203 ++ readBuffer s 80 2549

theorem assembled (high : ∀ j, j < 203 → t.getByte (dst j) = s.getByte (src j))
    (frame : ∀ p : Word, p.toNat < 2629 ∨ 2832 ≤ p.toNat → t.getByte p = s.getByte p) :
    readBuffer t 80 2752 = signature s := by
  apply readBuffer_eq_of_bytes
  intro j hj
  unfold signature
  by_cases low : j < 2549
  · rw [BitVec.extractLsb'_append_eq_of_add_le (by omega), frame]
    · exact readBuffer_getByte_eq s 80 2549 j low
    · left
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  · rw [BitVec.extractLsb'_append_eq_of_le (by omega),
      show 8*j - 8*2549 = 8*(j-2549) by omega,
      show BitVec.ofNat 64 (80+j) = dst (j-2549) by unfold dst; congr 1; omega,
      high _ (by omega)]
    exact readBuffer_getByte_eq s 0x72000 203 (j-2549) (by omega)

def returned (s : MachineState) (status : Word) :=
  (s.setReg .x10 status).setPC (s.getReg .x1 &&& ~~~1#64)

theorem accept (pc : s.pc = 0x68d4) : Steps image s 2 2 (returned s 1) := by
  have run := symRun_sound good ok_at s pc True.intro
  have eq : good.res.toState s = returned s 1 := by
    apply MachineState.ext' <;> try rfl
    funext r
    cases r <;> rfl
  rw [eq] at run
  exact run

theorem refuse (pc : s.pc = 0x68dc) : Steps image s 2 2 (returned s 0) := by
  have run := symRun_sound bad fail_at s pc True.intro
  have eq : bad.res.toState s = returned s 0 := by
    apply MachineState.ext' <;> try rfl
    funext r
    cases r <;> rfl
  rw [eq] at run
  exact run

private theorem checked (pc : s.pc = 0x74ac) :
    Steps image s 1 1 (s.setPC (if s.getReg .x10 ≠ 0 then 0x74b4 else 0x74b0)) := by
  have op : fetch image s = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch_at check_at 0 _ rfl s pc).trans rfl
  have step : ordinaryStep s (.base (.BNE .x10 .x0 8)) =
      some (s.setPC (if s.getReg .x10 ≠ 0 then 0x74b4 else 0x74b0)) := by
    rw [classify_sound (m := .branch .ne .x10 .x0 8) rfl, Micro.exec, pc]
    simp only [CmpOp.eval, bne_iff_ne, show s.getReg .x0 = 0 from rfl]
    rfl
  exact .step op step (.refl _)

def finished (s : MachineState) := success.res.toState (s.setPC 0x74b4)

theorem nonzero (pc : s.pc = 0x74ac) (ok : s.getReg .x10 ≠ 0) (h : Hash) (fuel : Nat) :
    evalWithAnswerFn h (Riscv.execute image (fuel+4) s) =
      ⟨.success, finished s, 4, 0⟩ := by
  have run := checked pc
  rw [if_pos ok] at run
  have endRun := symRun_sound success exit_at (s.setPC 0x74b4) rfl True.intro
  have op : fetch image (finished s) = some (.base .ECALL) :=
    (CodeAt.fetch_at exit_at 2 _ rfl _ rfl).trans rfl
  have path : Steps image s 3 3 (finished s) := run.trans endRun
  rw [show fuel+4 = fuel+1+3 from rfl, path.execute, evalWithAnswerFn_map,
    execute_halt fuel op rfl]
  rfl

theorem zero (pc : s.pc = 0x74ac) (bad : s.getReg .x10 = 0) (h : Hash) (fuel : Nat) :
    evalWithAnswerFn h (Riscv.execute image (fuel+5) s) =
      ⟨.failure, Scan.halt (s.setPC 0x136c), 5, 0⟩ := by
  have run := checked pc
  rw [if_neg (not_not.mpr bad)] at run
  let u := s.setPC 0x74b0
  have op : fetch image u = some (.base (.JAL .x0 (BitVec.ofInt 21 (-24900)))) :=
    (CodeAt.fetch_at check_at 1 _ rfl u rfl).trans rfl
  have step : ordinaryStep u (.base (.JAL .x0 (BitVec.ofInt 21 (-24900)))) =
      some (s.setPC 0x136c) := by
    change some (s.setPC (0x74b0 + signExtend21 (BitVec.ofInt 21 (-24900)))) = _
    rw [show 0x74b0 + signExtend21 (BitVec.ofInt 21 (-24900)) = 0x136c by decide +kernel]
  have jump : Steps image u 1 1 (s.setPC 0x136c) := .step op step (.refl _)
  rw [show fuel+5 = fuel+3+2 from rfl, (run.trans jump).execute,
    evalWithAnswerFn_map, Scan.failure rfl]
  rfl

theorem rejected (pc : s.pc = 0x68dc) (link : s.getReg .x1 = 0x74ac)
    (h : Hash) (fuel : Nat) :
    evalWithAnswerFn h (Riscv.execute image (fuel+7) s) =
      ⟨.failure, Scan.halt ((returned s 0).setPC 0x136c), 7, 0⟩ := by
  have ret : (returned s 0).pc = 0x74ac := by
    change s.getReg .x1 &&& ~~~1#64 = _
    rw [link]
    rfl
  rw [show fuel+7 = fuel+5+2 from rfl, (refuse pc).execute, evalWithAnswerFn_map,
    zero ret rfl]
  rfl

theorem packed (pc : s.pc = 0x68b4) (temp : s.getReg .x5 = 0x72000)
    (link : s.getReg .x1 = 0x74ac) :
    ∃ t, readBuffer t 80 2752 = signature s ∧
      (∀ p : Word, p.toNat < 2629 ∨ 2832 ≤ p.toNat → t.getByte p = s.getByte p) ∧
      ∀ (h : Hash) (fuel : Nat), evalWithAnswerFn h (Riscv.execute image (fuel+1024) s) =
        ⟨.success, t, 1024, 0⟩ := by
  obtain ⟨u, run, last, regs, high, frame⟩ := transfer pc temp
  have ret : (returned u 1).pc = 0x74ac := by
    change u.getReg .x1 &&& ~~~1#64 = _
    rw [regs .x1 (by decide), link]
    rfl
  refine ⟨finished (returned u 1), assembled (t := u) high frame, frame, ?_⟩
  intro h fuel
  have nz : (returned u 1).getReg .x10 ≠ 0 := by
    change (1 : Word) ≠ 0
    decide
  rw [show fuel+1024 = fuel+4+1020 from rfl, (run.trans (accept last)).execute,
    evalWithAnswerFn_map, nonzero ret nz]
  rfl

/-- Both routes close without a compression, even if the execution
budget cuts the copy short. -/
theorem terminal (link : s.getReg .x1 = 0x74ac)
    (site : (s.pc = 0x68b4 ∧ s.getReg .x5 = 0x72000) ∨ s.pc = 0x68dc)
    (h : Hash) : FixedSegment image h (fun _ => False) s 0 1024 := by
  rcases site with ⟨pc,temp⟩ | pc
  · obtain ⟨t,_,_,run⟩ := packed pc temp link
    have path := FixedSegment.of_finished (image := image) (s := s) (h := h) (0+1024)
      (by rw [run]; intro no; cases no)
    rw [run] at path
    exact path
  · have path := FixedSegment.of_finished (image := image) (s := s) (h := h) (0+7)
      (by rw [rejected pc link]; intro no; cases no)
    rw [rejected pc link] at path
    exact path.weaken le_rfl (by change 7 ≤ 1024; decide)

#print axioms terminal
#print axioms enter
#print axioms assembled
#print axioms rejected
#print axioms packed
end Alias29.U2752.Signer.PackTail
