import SignLogCapLowerCore2752
import SignLogCapLowerBranch2752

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
variable {l : Layer} {a b : Account} {s t : MachineState} {i d step : Nat}

structure Waiting (l : Layer) (a : Account) (s : MachineState) (i step : Nat) : Prop where
  inner : i ∈ pairs l
  ctrl : Control s i step 0
  len : Lengths a i step 0
  lower : 2 ≤ i → a.swept i = start step ∧ a.len i < capacity l i

inductive Stack (l : Layer) (a : Account) (s : MachineState) : Nat → Nat → Prop where
  | root : Stack l a s 1 0
  | push {i d step : Nat} : Stack l a s i d → Waiting l a s i step →
      Stack l a s (supplier i step) (d+1)

theorem Stack.bounds (path : Stack l a s i d) :
    1 ≤ i ∧ i < count l ∧ d ≤ i ∧ (d = 0 ↔ i = 1) := by
  induction path with
  | root => cases l <;> decide
  | @push j n k _ wait ih =>
    have := Finset.mem_Ico.mp wait.inner
    unfold supplier
    omega

theorem Stack.move (path : Stack l a s i d)
    (mem : ∀ j, j < i → t.getMem (addr j+24) = s.getMem (addr j+24))
    (lens : ∀ j, j/2 < i → b.len j = a.len j)
    (index : ∀ j, j < i → b.swept j = a.swept j) : Stack l b t i d := by
  induction path with
  | root => exact .root
  | @push j n k _ wait ih =>
    have h := Finset.mem_Ico.mp wait.inner
    have lt : j < supplier j k := by unfold supplier; omega
    have earlier := ih (fun z hz => mem z (hz.trans lt))
      (fun z hz => lens z (hz.trans lt)) (fun z hz => index z (hz.trans lt))
    refine .push earlier ⟨wait.inner,wait.ctrl.move (mem _ lt),
      wait.len.retain (fun z hz => lens z (by omega)),?_⟩
    intro lo
    rw [index j lt,lens j (by omega)]
    exact wait.lower lo

theorem Stack.kept (path : Stack l a s i d) (keep : TopSeek.Kept s t) :
    Stack l a t i d :=
  path.move (fun _ _ => congrFun keep.mem _) (fun _ _ => rfl) (fun _ _ => rfl)

theorem Stack.scan {x : Word} (path : Stack l a s i d) (v : Nat)
    (ptr : s.getReg .x4 = addr i) (chg : Changed s t x) : Stack l (a.scan i v) t i d := by
  have hi := path.bounds.2.1
  refine path.move ?_ (fun _ _ => rfl) ?_
  · intro j lt
    apply chg.keep
    rw [stateAddr,ptr]
    intro eq
    exact lt.ne (offset_eq (lt.trans hi) hi (by decide) (by decide) eq).1
  · intro j lt; simp [Account.scan,lt.ne]

#print axioms Stack.bounds
#print axioms Stack.move
#print axioms Stack.scan
end Alias29.U2752.LogHeap.Meter
