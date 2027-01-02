import SignStoreOwner

/-! A miss reloads the owner's saved link and takes the retry branch.
A propagated stop at the same return sequence takes the reject branch. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

def Height.miss : Height → Word
  | .four => 0x7c1c | .five => 0x8400 | .six => 0x8c64

def exitCode : Code := [0x00000513, 0x0001b083, 0x00008067]
def rejectTest : Code := [0x00400313, 0x00651463]
def retryTest : Code := [0x00051463]

abbrev miss.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.c 0#64) }, [], []⟩, (.c 0x1004#64), .fuel, 1, 1⟩
theorem miss : (symRun {} [0x00000513] 0x1000#64 1) = some miss.res := by rfl
abbrev load.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.ld (.reg .x3)) }, [], [.valid ⟨(some (.reg .x3)), 0#64⟩ 8]⟩, (.c 0x1004#64), .fuel, 1, 1⟩
theorem load : (symRun {} [0x0001b083] 0x1000#64 1) = some load.res := by rfl
abbrev testStop.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.c 4#64) }, [], []⟩, (.ite .ne (.reg .x10) (.c 4#64) (.c 0x100c#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem testStop : (symRun {} rejectTest 0x1000#64 2) = some testStop.res := by rfl
abbrev testMiss.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (.reg .x10) (.c 0#64) (.c 0x1008#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem testMiss : (symRun {} retryTest 0x1000#64 1) = some testMiss.res := by rfl

private theorem exit_at (h : Height) : CodeAt image h.miss exitCode := by
  cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {s t : MachineState} {h : Height}

private theorem return_run (pc : s.pc = h.miss + 4)
    (ctrl : s.getReg .x3 = 0x100000) (link : s.getMem 0x100000 = h.link) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = h.link ∧ t.getReg .x10 = s.getReg .x10 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ a, t.getMem a = s.getMem a := by
  have code : CodeAt image (h.miss + 4) [0x0001b083] :=
    CodeAt.sub (exit_at h) 1 1 (by decide)
  have ok : load.res.obligs s := by
    change accessValid (s.getReg .x3 + 0) 8 = true
    rw [ctrl]; decide
  have r := symRun_reloc load (by decide) code s pc ok
  let u := load.res.st.toState s (load.res.pc.eval s + (h.miss + 4 - 0x1000#64))
  have up : u.pc = h.miss + BitVec.ofNat 64 (4*2) := by cases h <;> rfl
  have ra : u.getReg .x1 = h.link := by
    change s.getMem (s.getReg .x3) = _
    rw [ctrl,link]
  refine ⟨_,r.trans (Steps.of_ret (exit_at h) 2 rfl u up),?_,rfl,rfl,fun _ => rfl⟩
  change u.getReg .x1 &&& ~~~1#64 = _
  rw [ra]
  cases h <;> rfl

private theorem jump {src dst : Word} {w : BitVec 32} (pc : s.pc = src)
    (op : fetch image s = decodeInstruction w)
    (decode : decodeInstruction w = some (.base (.JAL .x0 ((dst-src).truncate 21))))
    (target : src + signExtend21 ((dst-src).truncate 21) = dst) :
    Steps image s 1 1 (s.setPC dst) := by
  have step : ordinaryStep s (.base (.JAL .x0 ((dst-src).truncate 21))) =
      some (s.setPC (s.pc + signExtend21 ((dst-src).truncate 21))) := rfl
  rw [pc,target] at step
  exact .step (op.trans decode) step (.refl _)

private theorem jump_retry (pc : s.pc = h.link + 16) :
    Steps image s 1 1 (s.setPC 0x1450) := by
  have hp : s.pc = h.call + BitVec.ofNat 64 (4*5) := pc.trans (by cases h <;> rfl)
  have op := CodeAt.fetch_at (wrapper_at h) 5 h.jumpRetry rfl s hp
  exact jump pc op (by cases h <;> rfl) (by cases h <;> rfl)

private theorem jump_reject (pc : s.pc = h.link + 8) :
    Steps image s 1 1 (s.setPC 0x136c) := by
  have hp : s.pc = h.call + BitVec.ofNat 64 (4*3) := pc.trans (by cases h <;> rfl)
  have op := CodeAt.fetch_at (wrapper_at h) 3 h.jumpReject rfl s hp
  exact jump pc op (by cases h <;> rfl) (by cases h <;> rfl)

private theorem probe (pc : s.pc = h.link) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = (if s.getReg .x10 = 4 then h.link + 8 else h.link + 12) ∧
      t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have code : CodeAt image h.link rejectTest := by
    have op := CodeAt.sub (wrapper_at h) 1 2 (by cases h <;> decide)
    cases h <;> exact op
  refine ⟨_,symRun_reloc testStop (by decide) code s pc True.intro,?_,rfl,rfl,fun _ => rfl⟩
  simp only [SymState.toState_pc, testStop.res, E.eval, CmpOp.eval, bne_iff_ne]
  change (if s.getReg .x10 ≠ 4 then 4108 else 4104) + (h.link - 0x1000) = _
  split_ifs <;> first | contradiction | (cases h <;> rfl)

private theorem zero (pc : s.pc = h.link + 12) (missed : s.getReg .x10 = 0) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = 0x1450 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have code : CodeAt image (h.link + 12) retryTest := by
    have op := CodeAt.sub (wrapper_at h) 4 1 (by cases h <;> decide)
    cases h <;> exact op
  have r := symRun_reloc testMiss (by decide) code s pc True.intro
  let u := testMiss.res.st.toState s (testMiss.res.pc.eval s + (h.link + 12 - 0x1000#64))
  have up : u.pc = h.link + 16 := by
    simp only [u, SymState.toState_pc, testMiss.res, E.eval, CmpOp.eval, missed]
    cases h <;> rfl
  exact ⟨_,r.trans (jump_retry up),rfl,rfl,fun _ => rfl⟩

/-- The caller checks x10 immediately after the tree has returned. -/
theorem link_retry (pc : s.pc = h.link) (missed : s.getReg .x10 = 0) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = 0x1450 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨w,g,f,y,d,k⟩ := probe pc
  rw [missed, if_neg (by decide)] at f
  obtain ⟨t,j,p,a,l⟩ := zero f (y.trans missed)
  exact ⟨t,g.trans j,p,a.trans d,fun z => (l z).trans (k z)⟩

theorem link_reject (pc : s.pc = h.link) (stop : s.getReg .x10 = 4) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = 0x136c ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨w,g,f,_,d,k⟩ := probe pc
  rw [if_pos stop] at f
  exact ⟨_,g.trans (jump_reject f),rfl,d,k⟩

theorem return_retry (pc : s.pc = h.miss + 4)
    (ctrl : s.getReg .x3 = 0x100000) (link : s.getMem 0x100000 = h.link)
    (missed : s.getReg .x10 = 0) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = 0x1450 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨v,q,e,x,b,m⟩ := return_run pc ctrl link
  obtain ⟨t,j,p,a,l⟩ := link_retry e (x.trans missed)
  exact ⟨t,q.trans j,p,a.trans b,fun z => (l z).trans (m z)⟩

/-- A miss overwrites any previous x10 status. The only memory premise
is the saved link, as installed by `to_seek`. -/
theorem miss_retry (pc : s.pc = h.miss)
    (ctrl : s.getReg .x3 = 0x100000) (link : s.getMem 0x100000 = h.link) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = 0x1450 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have code : CodeAt image h.miss [0x00000513] := by
    have op := CodeAt.sub (exit_at h) 0 1 (by decide)
    cases h <;> exact op
  have r := symRun_reloc miss (by decide) code s pc True.intro
  let u := miss.res.st.toState s (miss.res.pc.eval s + (h.miss - 0x1000#64))
  have up : u.pc = h.miss + 4 := by cases h <;> rfl
  obtain ⟨t,j,p,a,l⟩ := return_retry up ctrl link rfl
  exact ⟨t,r.trans j,p,a,l⟩

/-- A propagated stop bypasses the miss instruction. -/
theorem stop_reject (pc : s.pc = h.miss + 4)
    (ctrl : s.getReg .x3 = 0x100000) (link : s.getMem 0x100000 = h.link)
    (stop : s.getReg .x10 = 4) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = 0x136c ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨v,q,e,x,b,m⟩ := return_run pc ctrl link
  obtain ⟨t,j,p,a,l⟩ := link_reject e (x.trans stop)
  exact ⟨t,q.trans j,p,a.trans b,fun z => (l z).trans (m z)⟩

#print axioms link_retry
#print axioms link_reject
#print axioms return_retry
#print axioms miss_retry
#print axioms stop_reject
end Alias29.U2752.Signer.Scan.Stores.Owner
