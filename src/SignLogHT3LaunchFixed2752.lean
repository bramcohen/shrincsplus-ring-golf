import SignLogHT3Launch2752
import HT3LaunchSigner2752

/-! See docs/reduction/SignLogHT3WalkEntry2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Builder
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open HT3.Launch (First)
open Signer.Entry (treeState)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000

variable {sk : SecretKey} {h : Hash} {E : MachineState}

/-- The first parent seek, including installation and the first tip. -/
theorem launch_fixed (key : readBuffer E 0 32 = sk) (h : Hash) :
    FixedSegment image h (First sk h) (treeState E) 380724 89047877 := by
  obtain ⟨r,i,j,run,_,bound,first⟩ :=
    signer (s := treeState E) (sk := sk) rfl rfl key h
  have eq : evalWithAnswerFn h (Riscv.execute image i (treeState E)) =
      ⟨.unfinished,r,j,380724⟩ := by
    have e := run 0
    rw [Nat.zero_add,evaluated_execute_zero] at e
    simpa [Execution.charge] using e
  have path := FixedSegment.of_prefix (image := image) (h := h) (s := treeState E)
    (post := First sk h) i (by rw [eq]; exact fun _ => first)
  rw [eq] at path
  exact path.weaken le_rfl ((Nat.sub_le j _).trans bound)

theorem launch_input (sk : SecretKey) (m : Message) (h : Hash) :
    FixedSegment image h (First sk h)
      (treeState (initialState sub .sign (sk,m))) 380724 89047877 := by
  have inputs : (readBuffer (initialState sub .sign (sk,m)) 0 32,
      readBuffer (initialState sub .sign (sk,m)) 48 32) = (sk,m) :=
    (loaded (kg := Keygen.Image2752.image) (sg := image) (vf := Verifier.image)
      .sign (sk,m) SignerLog.size_lt_limit).inputs
  exact launch_fixed (Prod.mk.inj inputs).1 h

theorem launch_bind (sk : SecretKey) (m : Message) (h : Hash) {post : MachineState → Prop}
    (walk : ∀ r, First sk h r → FixedSegment image h post r 228327 4318522852) :
    FixedSegment image h post (treeState (initialState sub .sign (sk,m))) 609051 4408522852 :=
  ((launch_input sk m h).bind walk).weaken (by decide) (by decide)

#print axioms launch_fixed
#print axioms launch_input
#print axioms launch_bind
end Alias29.U2752.SignerLog.HT3Builder
