import SignLogCapLowerPosition2752
import SignLogHeapTip2752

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

theorem initial_stack (read : ∀ j, 1 ≤ j → j < count l → Fields l j s)
    (d : Nat) (hi : 2^d < count l) : Stack l Account.empty s (2^d) d := by
  induction d with
  | zero => exact .root
  | succ d ih =>
    rw [pow_succ,Nat.mul_comm] at hi ⊢
    have even : count l % 2 = 0 := by cases l <;> decide
    have lo : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
    have small : 2^d < count l := by omega
    have wait : Waiting l Account.empty s (2^d) 0 :=
      ⟨Finset.mem_Ico.mpr ⟨lo,by omega⟩,control_empty (read _ lo small) small,
        Lengths.initial _,fun h => ⟨rfl,cap_pos h small⟩⟩
    exact (ih small).push wait

theorem first_core (first : First l s t) : Core l Account.empty t := by
  obtain ⟨_,_,idx⟩ := first.heap
  exact ⟨⟨⟨first.mode,first.packet,first.size,first.output,first.radix⟩,
    first.control,first.root,first.batch⟩,frames_empty first.toReady.read,Arena.empty idx⟩

theorem first_point (first : First l s t) :
    Point l Account.empty t (64*(LowerFrames.joins l+1)+6) := by
  have hi : cut l < count l := by cases l <;> decide
  have lo : 2 ≤ cut l := by cases l <;> decide
  have eq : 2^(LowerFrames.joins l+1) = cut l := by cases l <;> decide
  have path := initial_stack first.toReady.read (LowerFrames.joins l+1) (by rw [eq]; exact hi)
  rw [eq] at path
  exact .leaf path (all_empty first.toReady.read) first.pc first.frame
    (by cases l <;> decide) (cap_pos lo hi)

theorem first_entry (p : Place) (first : First l s t) :
    ∃ b o, Entry p l t b o ∧ b ≤ 2*slots l ∧ 200000 + o ≤ work l := by
  let q := 64*(LowerFrames.joins l+1)+6
  have budget := (Account.zero l).1.budget.2
  have := budget_room l
  refine ⟨blocksLeft l Account.empty,remaining l Account.empty q,
    ⟨_,_,first_core first,rfl,rfl,.inl (first_point first)⟩,?_,?_⟩
  · unfold blocksLeft; omega
  · unfold remaining; omega

#print axioms initial_stack
#print axioms first_core
#print axioms first_point
#print axioms first_entry
end Alias29.U2752.LogHeap.Meter
