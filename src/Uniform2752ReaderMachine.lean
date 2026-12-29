import SignAttachedResult
import Images2752

/-!
# The signer trace for the reader rows (R1, machine layer, first part)

A fixed HASH answer function `h`, secret `sk` and message `m` determine the signer's trace:
`stateAt h sk m n` is the machine state after `n` steps of `images2752`'s sign image from its
`initialState` (frozen after a halt or a fault, as `execute` reports it). `Success` is the
`success` exit within `CYCLE_LIMIT`, i.e. `images2752.run .sign` outputs a signature.

`Invocation l h sk m i j`: a call of the lower tree `l` (ht2, ht1, ht0; one call site each,
`Attached.callPC`) at step `i`, returning at the first later step `j ≤ CYCLE_LIMIT` with
`pc = resultPC l`. `ZeroReturn` adds return value 0, which `Attached.dispatch` sends to
`missPC l` (the paid miss). These are the events the zero sets of the rows collect.
-/
set_option autoImplicit false

namespace Uniform2752.Reader.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752 Alias29.U2752.Signer.Scan

noncomputable section

/-- The sign image of the 2,752 submission. -/
def img : Image := images2752.image .sign

/-- The loaded initial state for signing `m` under `sk`. -/
def start (sk : SecretKey) (m : Message) : MachineState :=
  initialState images2752 .sign (sk, m)

/-- The execution after `n` steps against the fixed answer function `h`. -/
def run (h : Hash) (sk : SecretKey) (m : Message) (n : ℕ) : Execution :=
  evalWithAnswerFn h (execute img n (start sk m))

def stateAt (h : Hash) (sk : SecretKey) (m : Message) (n : ℕ) : MachineState :=
  (run h sk m n).state

/-- A successful sign: the `success` exit within the cycle limit. -/
def Success (h : Hash) (sk : SecretKey) (m : Message) : Prop :=
  (run h sk m CYCLE_LIMIT).exit = .success

/-- A call of lower tree `l` at step `i` returning at the first later step `j`. -/
structure Invocation (l : Attached.Layer) (h : Hash) (sk : SecretKey) (m : Message) (i j : ℕ) :
    Prop where
  lt : i < j
  le : j ≤ CYCLE_LIMIT
  call : (stateAt h sk m i).pc = Attached.callPC l
  ret : (stateAt h sk m j).pc = Attached.resultPC l
  first : ∀ k, i < k → k < j → (stateAt h sk m k).pc ≠ Attached.resultPC l

/-- The return value at the result site. -/
def retVal (h : Hash) (sk : SecretKey) (m : Message) (j : ℕ) : Word :=
  (stateAt h sk m j).getReg .x10

/-- A completed zero return (a paid miss) of tree `l` inside a successful sign. -/
def ZeroReturn (l : Attached.Layer) (h : Hash) (sk : SecretKey) (m : Message) (i j : ℕ) : Prop :=
  Success h sk m ∧ Invocation l h sk m i j ∧ retVal h sk m j = 0

theorem invocation_unique {l : Attached.Layer} {h : Hash} {sk : SecretKey} {m : Message}
    {i j j' : ℕ} (a : Invocation l h sk m i j) (b : Invocation l h sk m i j') : j = j' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact b.first j a.lt hlt a.ret
  · exact a.first j' b.lt hlt b.ret

#print axioms invocation_unique
end
end Uniform2752.Reader.Machine
