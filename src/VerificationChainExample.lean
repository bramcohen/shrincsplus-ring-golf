import VerificationChainCalls

/-! Interpreter regression for whole-call composition with two test
routines. The first body has no HASH, the second has one, and each
has a one-cycle caller fee. The final accumulator holds the HASH answer. -/

namespace Alias29.U2752.VerifyChains.Whole.Example
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

/-- Set the length, set the destination, HASH, set halt mode, HALT. -/
def image : Image := ⟨[0x04000593, 0x04000613, 0x73, 0x00100293, 0x73], []⟩
def prep := execInstrBr initialMachine (.ADDI .x11 .x0 64)
def ready := execInstrBr prep (.ADDI .x12 .x0 64)
def done (answer : BitVec 256) := execInstrBr (writeHash ready answer) (.ADDI .x5 .x0 1)

def State : Nat → Type
  | 0 | 1 => Unit
  | _+2 => BitVec 256

def inv : (k : Nat) → State k → MachineState → Prop
  | 0, _, s => s = initialMachine
  | 1, _, s => s = ready
  | _+2, answer, s => s = done answer

def job : (j : Fin 2) → State j.val → OracleComp HashSpec (State (j.val+1))
  | ⟨0,_⟩, _ => id <$> (pure () : OracleComp HashSpec Unit)
  | ⟨1,_⟩, _ => id <$> hQuery (hashInput ready)

private theorem zero : Call image initialMachine (pure ()) id (inv 1) 0 1 := by
  have f1 : fetch image initialMachine = some (.base (.ADDI .x11 .x0 64)) := by
    rw [fetch, show initialMachine.pc = 0x1000 by rfl]
    rfl
  have f2 : fetch image prep = some (.base (.ADDI .x12 .x0 64)) := by
    rw [fetch, show prep.pc = 0x1004 by rfl]
    rfl
  have setup : Steps image initialMachine 1 1 prep := .step f1 rfl (.refl _)
  have body : Steps image prep 1 1 ready := .step f2 rfl (.refl _)
  refine ⟨prep, 1, 1, _, setup, le_rfl,
    (SimRun.of_steps body).conseq (by decide) (fun _ _ _ hp _ => hp), ?_⟩
  rintro t a c ⟨rfl, rfl⟩ _
  exact ⟨by decide, rfl, rfl, 0, 0, ready, .refl _, le_rfl, rfl⟩

private theorem one : Call image ready (hQuery (hashInput ready)) id (inv 2) 1 1 := by
  have op : fetch image ready = some (.base .ECALL) := by
    rw [fetch, show ready.pc = 0x1008 by rfl]
    rfl
  have body := SimRun.of_hash op rfl (by decide +kernel) rfl
  refine ⟨ready, 0, 0, _, .refl _, Nat.zero_le _,
    body.conseq (by decide) (fun _ _ _ hp _ => hp), ?_⟩
  rintro t a c ⟨rfl, rfl⟩ _
  have f : fetch image (writeHash ready a) = some (.base (.ADDI .x5 .x0 1)) := by
    rw [fetch, show (writeHash ready a).pc = 0x100c by rfl]
    rfl
  exact ⟨by decide +kernel, rfl, rfl, 1, 1, done a, .step f rfl (.refl _), le_rfl, rfl⟩

/-- Pay the full body bounds, two caller cycles and one halt cycle.
The bound of 76 is deliberately loose for this small test image. -/
theorem path (h : Hash) : VerifyStages.Across image h initialMachine 1 76 := by
  have digit : ∀ j x s, inv j.val x s →
      SimRun image s (job j x) (26 + 19*j.val + 1)
        (fun t y c => inv (j.val+1) y t ∧ Bill j.val (26 + 21*j.val + 1) c) := by
    intro j x s hs
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · change s = initialMachine at hs
      subst s
      exact zero.run
    · change s = ready at hs
      subst s
      exact one.run
  have run := vector inv (fun j : Fin 2 => j.val) (fun _ => 1) job digit () initialMachine rfl
  have exit : ∀ t a, inv 2 a t → Terminal image t (pure a) 1 0 1 := by
    intro t a ht
    change t = done a at ht
    subst t
    apply Terminal.halt _ rfl
    rw [fetch, show (done a).pc = 0x1010 by rfl]
    rfl
  rw [show (∑ j : Fin 2, j.val) = 1 by decide, show (∑ _ : Fin 2, 1 : Nat) = 2 by decide] at run
  exact (finish (post := inv 2) (rest := pure) run exit).across h

#print axioms path
end Alias29.U2752.VerifyChains.Whole.Example
