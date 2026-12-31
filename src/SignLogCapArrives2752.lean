import SignLogPackPrefix2752
import SignRouteOfferStep

/-! See docs/reduction/SignLogCapMeeting2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route.LowerCall (parent)
open TargetStages.Issue (Prefix)
set_option autoImplicit false

variable {l : Layer} {s t u : MachineState} {h : Hash}

def boundary (l : Layer) (s : MachineState) :=
  s.pc = (parent l).pc 55 ∨ s.pc = (parent l).base

def Arrives (h : Hash) (l : Layer) (s t : MachineState) : Prop :=
  ∃ n, Prefix image h (boundary l) s t n

theorem Arrives.unique (x : Arrives h l s t) (y : Arrives h l s u)
    (a : boundary l t) (b : boundary l u) : t = u := by
  obtain ⟨n,left⟩ := x
  obtain ⟨m,right⟩ := y
  have lrun := left.finish (Or.inl a) (Nat.le_max_left n m)
  have rrun := right.finish (Or.inl b) (Nat.le_max_right n m)
  exact congrArg Prod.fst (lrun.symm.trans rrun)

end Alias29.U2752.SignerLog.Scan.Offers
