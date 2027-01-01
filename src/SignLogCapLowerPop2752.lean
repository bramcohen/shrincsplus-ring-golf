import SignLogCapLowerPosition2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count cut addr)
open Uniform2752.JoinLabel (divisor)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

open LowerFrames (leaf_index)
open LogHeads.Append (pointer)
open LowerFrames (base addr_nat count_le w)
open TopSeek.Deep (Changed)
open TopSeek (stateAddr incWord)
open WordMem
open LowerFrames (seekPC tipPC)
open LogHeads.FreshDraw (RootFresh)
open Uniform2752.Digest (Place)
variable {l : Layer} {a : Account} {s t : MachineState} {i d step : Nat}

open Signer.Scan.Attached.Route.LowerCall (Safe Again)
variable {h : Hash} {x : Word} {r : Nat}

theorem Stack.pop (path : Stack l a s i (d+1)) (ptr : s.getReg .x4 = addr i)
    (rows : AllRows l a s) (out : Returned l s t)
    (tag : i = 2 ∨ i = 3 → ∃ z : Fin 128,
      pointer t (record l i (a.len i)+24) = w z.val) : Point l (a.bump i) t (64*d) := by
  have hi := path.bounds.2.1
  cases path with
  | @push j _ step parent wait =>
    have h := Finset.mem_Ico.mp wait.inner
    have := adjacent j step
    have parentEq : supplier j step / 2 = j := by omega
    have small : j < supplier j step := by omega
    have top : j < count l := by omega
    have rest := rows.returned out hi ptr
    rw [parentEq] at rest
    have path' : Stack l (a.bump (supplier j step)) t j d := by
      refine parent.move (fun z hz => out.control hi ptr (hz.trans top)) ?_ (fun _ _ => rfl)
      intro k lt
      have ne : k ≠ supplier j step := by omega
      simp [Account.bump,ne]
    refine Point.back (i := j) (step := step) ⟨path',wait.inner,rest,out.pc,
      (out.regs _ (by decide)).trans ptr,wait.ctrl.move (out.control hi ptr top),wait.len.bump,?_,?_⟩
    · intro lo
      have eq : (a.bump (supplier j step)).len j = a.len j := by simp [Account.bump,small.ne]
      rw [eq]
      exact wait.lower lo
    · intro root
      have label := tag (by omega)
      rw [wait.len.draw,Nat.add_zero] at label
      exact label

theorem Stack.depth (path : Stack l a s i d) : d ≤ 1984 :=
  path.bounds.2.2.1.trans (path.bounds.2.1.le.trans (count_le l))

theorem Stack.nonroot (path : Stack l a s i (d+1)) : 2 ≤ i := by
  have := path.bounds
  omega

#print axioms Stack.pop
#print axioms Stack.depth
end Alias29.U2752.LogHeap.Meter
