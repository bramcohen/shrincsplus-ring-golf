import Images2752
import InputLayout2752
import SignStartupGuard
import SignGateBranch
import PaidSignPaths

/-! The 2,752-byte signer from the contest loader to HT3 and the dispatch
at its return address. The call changes x2 from the data base to the
persistent state pointer. Neither path through the dispatch changes the
selected pointers in x17 and x18 before the next routine. -/

namespace Alias29.U2752.Signer.Entry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.StartupGuard (Inputs)
open PaidSign (Piece)
set_option autoImplicit false
set_option maxRecDepth 5500

def callCode : List (BitVec 32) := [0x00002137, 0x8d010113, 0x00000593, 0x7fc040ef]

private theorem startup_at :
    CodeAt image 0x1000 (callCode ++ [0x00051463, 0x3580006f]) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev setup.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x1010#64), r2 := (.c 0x18d0#64), r11 := (.c 0#64) }, [], []⟩, (.c 0x5808#64), .jump, 4, 4⟩
theorem setup : (symRun {} callCode 0x1000 4) = some setup.res := by rfl

def treeState (s : MachineState) := setup.res.toState s

variable {s t : MachineState} {sk : SecretKey} {m : Message}

theorem call (pc : s.pc = 0x1000) : Steps image s 4 4 (treeState s) := by
  have code : CodeAt image 0x1000 callCode := CodeAt.sub startup_at 0 4 (by decide)
  exact symRun_sound setup code s pc True.intro

/-- Tree index zero, with the exact link, state base, inputs and scratch.
The top-tree generator reads the high half of the key at 16 and 24. -/
structure Invocation (sk : SecretKey) (m : Message) (s t : MachineState) : Prop where
  pc : t.pc = 0x5808
  ret : t.getReg .x1 = 0x1010
  base : t.getReg .x2 = 0x18d0
  index : t.getReg .x11 = 0
  other : ∀ r, r ≠ .x1 → r ≠ .x2 → t.getReg r = 0
  mem : t.mem = s.mem
  inputs : Inputs sk m t
  data : ∀ j (hj : j < image.data.length),
    t.getByte (BitVec.ofNat 64 (0xff6000 + j)) = image.data[j]
  zero : ∀ a : Word, OutsideInputs .sign a.toNat → a.toNat < 0xff6000 → t.getMem a = 0

theorem arguments (init : Loaded .sign image (sk,m) s) :
    Invocation sk m s (treeState s) := by
  have reads : (readBuffer s 0 32, readBuffer s 48 32) = (sk,m) := init.inputs
  obtain ⟨key, msg⟩ := Prod.mk.inj reads
  have inputs := Alias29.Images.StartupGuard.inputs (s := s) key msg
  have eq : (treeState s).mem = s.mem := rfl
  refine ⟨rfl, rfl, rfl, rfl, ?_, eq, inputs.move (fun _ _ => rfl), ?_, ?_⟩
  · intro r h₁ h₂
    by_cases ix : r = .x11
    · subst r; rfl
    · refine Eq.trans ?_ (init.other r h₂)
      have kept : RegsPreserved [.x1,.x2,.x11] s (treeState s) :=
        SymState.regsPreserved (st := setup.res.st) (by decide) s _
      exact kept r (by simp [h₁, h₂, ix])
  · intro j hj
    have read := init.data j hj
    rw [base_eq] at read
    exact read
  · intro a ha hi
    exact init.zero a ha (by rw [base_eq]; exact hi)

theorem initial (sk : SecretKey) (m : Message) :
    Loaded .sign image (sk,m) (initialState legacy2752 .sign (sk,m)) :=
  loaded (kg := Keygen.Image2752.image) (sg := image) (vf := Verifier.image)
    .sign (sk,m) size_lt_limit

/-- No premises on the initial registers, memory, key or message. -/
theorem start (sk : SecretKey) (m : Message) :
    let s := initialState legacy2752 .sign (sk,m)
    Steps image s 4 4 (treeState s) ∧ Invocation sk m s (treeState s) := by
  have init := initial sk m
  exact ⟨call init.pc, arguments init⟩

private theorem branch (pc : t.pc = 0x1010) :
    Steps image t 1 1 (t.setPC (if t.getReg .x10 = 0 then 0x1014 else 0x1018)) := by
  have op : fetch image t = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch_at startup_at 4 _ rfl t pc).trans rfl
  have step : ordinaryStep t (.base (.BNE .x10 .x0 8)) =
      some (t.setPC (if t.getReg .x10 = 0 then 0x1014 else 0x1018)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true,
      bne_iff_ne, show t.getReg .x0 = 0 from rfl, pc]
    by_cases hit : t.getReg .x10 = 0
    · rw [if_neg (not_not.mpr hit), if_pos hit]; rfl
    · rw [if_pos hit, if_neg hit]; rfl
  exact .step op step (.refl _)

/-- The selected pair goes straight to save_top without any further
register or memory edits. -/
theorem selected (pc : t.pc = 0x1010) (hit : t.getReg .x10 ≠ 0) :
    Steps image t 1 1 (t.setPC 0x1018) := by
  have run := branch pc
  rw [if_neg hit] at run
  exact run

theorem miss (pc : t.pc = 0x1010) (bad : t.getReg .x10 = 0) :
    Steps image t 2 2 (t.setPC 0x136c) := by
  have run := branch pc
  rw [if_pos bad] at run
  have jump : fetch image (t.setPC 0x1014) = some (.base (.JAL .x0 0x358)) :=
    (CodeAt.fetch_at startup_at 5 _ rfl _ rfl).trans rfl
  exact run.trans (.step jump rfl (.refl _))

/-- The zero return takes exactly five cycles including HALT, with no
additional compression. -/
theorem failure (pc : t.pc = 0x1010) (bad : t.getReg .x10 = 0) (h : Hash) (fuel : Nat) :
    evalWithAnswerFn h (Riscv.execute image (fuel+5) t) =
      ⟨.failure, Scan.halt (t.setPC 0x136c), 5, 0⟩ := by
  rw [show fuel+5 = fuel+3+2 from rfl, (miss pc bad).execute, evalWithAnswerFn_map,
    Scan.failure rfl]
  rfl

variable {h : Hash} {top post : MachineState → Prop} {treeBlocks restBlocks budget : Nat}

theorem reject (pc : t.pc = 0x1010) (bad : t.getReg .x10 = 0) :
    FixedSegment image h (fun _ => False) t 0 5 :=
  .steps (miss pc bad) (Scan.reject rfl)

/-- A tree proof can supply its selected-pair invariant only on a nonzero
return. Only that case needs a continuation at save_top. The call and
dispatch together consume zero of the setup compression allowance. -/
theorem startup (sk : SecretKey) (m : Message)
    (tree : ∀ u, Invocation sk m (initialState legacy2752 .sign (sk,m)) u →
      Piece image h (fun t => t.pc = 0x1010 ∧ (t.getReg .x10 ≠ 0 → top t)) u treeBlocks)
    (save : ∀ t : MachineState, t.pc = 0x1010 → t.getReg .x10 ≠ 0 → top t →
      Piece image h post (t.setPC 0x1018) restBlocks)
    (fits : treeBlocks + restBlocks ≤ budget) :
    Piece image h post (initialState legacy2752 .sign (sk,m)) budget := by
  obtain ⟨run, inv⟩ := start sk m
  have rest : ∀ t : MachineState, t.pc = 0x1010 ∧ (t.getReg .x10 ≠ 0 → top t) →
      Piece image h post t restBlocks := by
    rintro t ⟨pc, selectedPair⟩
    by_cases bad : t.getReg .x10 = 0
    · have closed := (reject (h := h) pc bad).bind (b' := restBlocks) (o' := 0)
        (final := post) (fun _ no => no.elim)
      rw [Nat.zero_add] at closed
      exact ⟨_, closed⟩
    · obtain ⟨_, next⟩ := save t pc bad (selectedPair bad)
      exact ⟨_, .steps (selected pc bad) next⟩
  obtain ⟨_, tail⟩ := (tree _ inv).bind rest
  exact ⟨_, .steps run (tail.weaken fits le_rfl)⟩

#print axioms call
#print axioms arguments
#print axioms initial
#print axioms start
#print axioms selected
#print axioms miss
#print axioms failure
#print axioms reject
#print axioms startup
end Alias29.U2752.Signer.Entry
