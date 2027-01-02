import SignHistoryRetry

/-! The three tree result dispatches in `attached` in generators/sign_image_2752.py.
Each JAL sets x1 to the start of a five-word dispatch. A callback stop
rejects, a miss goes to the layer's history handler, and every other
result falls through to the path load. -/
namespace Alias29.U2752.Signer.Scan.Attached
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 900000
attribute [local irreducible] SaltWire.index SaltWire.hide

/-- The three lower trees, in order of the calls in `attached`. -/
inductive Layer where
  | ht2 | ht1 | ht0

def callPC : Layer → Word
  | .ht2 => 0x1c84
  | .ht1 => 0x1e0c
  | .ht0 => 0x1f70

def treePC : Layer → Word
  | .ht2 => 0x4d18
  | .ht1 => 0x41ec
  | .ht0 => 0x3748

def resultPC (l : Layer) := callPC l + 4
def pathPC (l : Layer) := callPC l + 24

def missPC : Layer → Word
  | .ht2 => 0x142c
  | .ht1 => 0x143c
  | .ht0 => 0x1450

def stage : Layer → Stage
  | .ht2 => .third
  | .ht1 => .second
  | .ht0 => .first

/-- The JAL, dispatch and first instruction of the path. -/
private def code : Layer → List (BitVec 32)
  | .ht2 => [0x094030ef, 0x00400313, 0x00651463, 0xedcff06f, 0x00051463, 0xf94ff06f, 0x82813983]
  | .ht1 => [0x3e0020ef, 0x00400313, 0x00651463, 0xd54ff06f, 0x00051463, 0xe1cff06f, 0x82013983]
  | .ht0 => [0x7d8010ef, 0x00400313, 0x00651463, 0xbf0ff06f, 0x00051463, 0xcccff06f, 0x81813983]

private theorem code_at (l : Layer) : CodeAt image (callPC l) (code l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {s t entry : MachineState} {l : Layer}

theorem call (pc : s.pc = callPC l) :
    Steps image s 1 1 ((s.setReg .x1 (resultPC l)).setPC (treePC l)) := by
  let off := (treePC l - callPC l).truncate 21
  have block := code_at l
  have op : fetch image s = some (.base (.JAL .x1 off)) := by
    cases l <;> exact (CodeAt.fetch_at block 0 _ rfl s pc).trans rfl
  have step : ordinaryStep s (.base (.JAL .x1 off)) =
      some ((s.setReg .x1 (s.pc + 4)).setPC (s.pc + signExtend21 off)) := rfl
  rw [pc, show callPC l + signExtend21 off = treePC l by cases l <;> rfl] at step
  exact .step op step (.refl _)

def leafOffset : Layer → BitVec 12
  | .ht2 => 0x828
  | .ht1 => 0x820
  | .ht0 => 0x818

theorem path_load (pc : s.pc = pathPC l) :
    fetch image s = some (.base (.LD .x19 .x2 (leafOffset l))) := by
  have block := code_at l
  cases l <;> exact (CodeAt.fetch_at block 6 _ rfl s pc).trans rfl

def out (s : MachineState) (pc : Word) := (s.setReg .x6 4).setPC pc

theorem frame (s : MachineState) (pc : Word) :
    (out s pc).mem = s.mem ∧ (out s pc).getReg .x6 = 4 ∧ RegsPreserved [.x6] s (out s pc) := by
  refine ⟨rfl, rfl, ?_⟩
  intro r hr
  cases r <;> first | rfl | exact absurd hr (by decide)

def target (l : Layer) (x : Word) : Word :=
  if x = 4 then 0x136c else if x = 0 then missPC l else pathPC l

def cost (x : Word) : Nat := if x = 0 then 4 else 3

private theorem compare (s : MachineState) (r : Reg) :
    ordinaryStep s (.base (.BNE .x10 r 8)) =
      some (s.setPC (if s.getReg .x10 = s.getReg r then s.pc + 4 else s.pc + 8)) := by
  rw [classify_sound (m := .branch .ne .x10 r 8) rfl, Micro.exec]
  simp only [CmpOp.eval, bne_iff_ne, ite_not]

/-- Every return value, without a restriction on the other registers or memory.
The only write apart from PC is x6 := 4. Both far jumps use x0 for the link. -/
theorem dispatch (pc : s.pc = resultPC l) :
    Steps image s (cost (s.getReg .x10)) (cost (s.getReg .x10))
      (out s (target l (s.getReg .x10))) := by
  have block := code_at l
  let u := out s (callPC l + 8)
  have first : fetch image s = some (.base (.ADDI .x6 .x0 4)) := by
    cases l <;> exact (CodeAt.fetch_at block 1 _ rfl s pc).trans rfl
  have load : ordinaryStep s (.base (.ADDI .x6 .x0 4)) = some u := by
    change some (out s (s.pc + 4)) = _
    rw [pc, resultPC, BitVec.add_assoc]
    rfl
  have test : fetch image u = some (.base (.BNE .x10 .x6 8)) := by
    cases l <;> exact (CodeAt.fetch_at block 2 _ rfl u rfl).trans rfl
  have branch := compare u .x6
  by_cases stop : s.getReg .x10 = 4
  · let v := out s (callPC l + 12)
    rw [if_pos (show u.getReg .x10 = u.getReg .x6 from stop)] at branch
    have step : ordinaryStep u (.base (.BNE .x10 .x6 8)) = some v := by
      rw [branch]; cases l <;> rfl
    let off := (0x136c - (callPC l + 12)).truncate 21
    have op : fetch image v = some (.base (.JAL .x0 off)) := by
      cases l <;> exact (CodeAt.fetch_at block 3 _ rfl v rfl).trans rfl
    have jump : ordinaryStep v (.base (.JAL .x0 off)) = some (out s 0x136c) := by
      change some (v.setPC (v.pc + signExtend21 off)) = _
      rw [show v.pc = callPC l + 12 from rfl,
        show callPC l + 12 + signExtend21 off = 0x136c by cases l <;> unfold off <;> decide +kernel]
      rfl
    have nz : s.getReg .x10 ≠ 0 := by rw [stop]; decide
    rw [target, if_pos stop, cost, if_neg nz]
    exact .step first load (.step test step (.step op jump (.refl _)))
  let v := out s (callPC l + 16)
  rw [if_neg (show u.getReg .x10 ≠ u.getReg .x6 from stop)] at branch
  have step : ordinaryStep u (.base (.BNE .x10 .x6 8)) = some v := by
    rw [branch]; cases l <;> rfl
  have testZero : fetch image v = some (.base (.BNE .x10 .x0 8)) := by
    cases l <;> exact (CodeAt.fetch_at block 4 _ rfl v rfl).trans rfl
  have branchZero := compare v .x0
  rw [target, if_neg stop, cost]
  by_cases miss : s.getReg .x10 = 0
  · let w := out s (callPC l + 20)
    rw [if_pos (show v.getReg .x10 = v.getReg .x0 from miss)] at branchZero
    have zero : ordinaryStep v (.base (.BNE .x10 .x0 8)) = some w := by
      rw [branchZero]; cases l <;> rfl
    let off := (missPC l - (callPC l + 20)).truncate 21
    have op : fetch image w = some (.base (.JAL .x0 off)) := by
      cases l <;> exact (CodeAt.fetch_at block 5 _ rfl w rfl).trans rfl
    have jump : ordinaryStep w (.base (.JAL .x0 off)) = some (out s (missPC l)) := by
      change some (w.setPC (w.pc + signExtend21 off)) = _
      rw [show w.pc = callPC l + 20 from rfl,
        show callPC l + 20 + signExtend21 off = missPC l by cases l <;> unfold off <;> decide +kernel]
      rfl
    rw [if_pos miss, if_pos miss]
    exact .step first load (.step test step (.step testZero zero (.step op jump (.refl _))))
  · rw [if_neg (show v.getReg .x10 ≠ v.getReg .x0 from miss)] at branchZero
    have hit : ordinaryStep v (.base (.BNE .x10 .x0 8)) = some (out s (pathPC l)) := by
      rw [branchZero]; cases l <;> rfl
    rw [if_neg miss, if_neg miss]
    exact .step first load (.step test step (.step testZero hit (.refl _)))

/-- A selected pair falls through, preserving the two node pointers. -/
theorem selected (pc : s.pc = resultPC l) (hit : s.getReg .x10 = 1) :
    Steps image s 3 3 (out s (pathPC l)) := by
  have run := dispatch pc
  rw [hit] at run
  exact run

theorem missed (pc : s.pc = resultPC l) (miss : s.getReg .x10 = 0) :
    Steps image s 4 4 (out s (missPC l)) := by
  have run := dispatch pc
  rw [miss] at run
  exact run

theorem stopped (pc : s.pc = resultPC l) (stop : s.getReg .x10 = 4) :
    Steps image s 3 3 (out s 0x136c) := by
  have run := dispatch pc
  rw [stop] at run
  exact run

/-- Counting the rejecting ECALL, the stop takes six cycles and zero compressions. -/
theorem stopped_failure (pc : s.pc = resultPC l) (stop : s.getReg .x10 = 4)
    (h : Hash) (fuel : Nat) :
    evalWithAnswerFn h (Riscv.execute image (fuel+6) s) =
      ⟨.failure, halt (out s 0x136c), 6, 0⟩ := by
  rw [show fuel+6 = fuel+3+3 from rfl, (stopped pc stop).execute,
    evalWithAnswerFn_map, failure rfl]
  rfl

theorem stopped_piece (pc : s.pc = resultPC l) (stop : s.getReg .x10 = 4)
    (h : Hash) : Piece image h (fun _ => False) s 0 :=
  ⟨6, .steps (o := 3) (stopped pc stop) (reject rfl)⟩

/-- Only the relevant saved bitmap fields are required. HT0 skips both updates. -/
def pointers (s : MachineState) (p : Place) : Layer → Prop
  | .ht2 => s.getMem 0x1910 = Bitmap.addr3 p
  | .ht1 => s.getMem 0x1918 = Bitmap.addr2 p ∧ s.getMem 0x1920 = Bitmap.mask p
  | .ht0 => True

variable {h : Hash} {n k : ℕ} {mark : Mark} {st : St} {p : Place}

theorem failure_site (ptr : pointers t p l) :
    FailureAt (out t (missPC l)) p (stage l) := by
  cases l with
  | ht2 | ht1 => exact ⟨rfl, ptr⟩
  | ht0 => rfl

/-- From the result PC through the history update and retry, including
exhaustion. The caller supplies the paid state at the return from the tree. -/
theorem failed (live : Live entry h mark (savedHistory entry h) (n+1) (k+1) st s)
    (pc : t.pc = resultPC l) (miss : t.getReg .x10 = 0)
    (ptr : pointers t p l) (base : t.getReg .x2 = 0x18d0)
    (paid : (t.getMem 0x18d8).toNat + k = 26)
    (ix : 0 < k → t.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (keep : ∀ a, RetryWord a ∨ Bitmap.Region a → t.getMem a = s.getMem a) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let next : St := ((p,stage l)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    Piece image h (after entry h mark (savedHistory entry h) n k (.retry next)) t 0 := by
  obtain ⟨_, tail⟩ := live.failed (failure_site ptr) base paid ix keep
  exact ⟨_, .steps (missed pc miss) tail⟩

end Alias29.U2752.Signer.Scan.Attached
