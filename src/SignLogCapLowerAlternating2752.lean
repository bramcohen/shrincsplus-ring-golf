import SignLogCapLowerSides2752
import SignLogCapLowerOrdered2752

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
variable {l : Layer} {a b : Account} {i step j : Nat}

structure Lengths (a : Account) (i step extra : Nat) : Prop where
  draw : a.len (supplier i step) = step/2 + extra
  peer : a.len (partner i step) = width step

theorem adjacent (i step : Nat) :
    (supplier i step = 2*i ∧ partner i step = 2*i+1) ∨
    (supplier i step = 2*i+1 ∧ partner i step = 2*i) := by
  unfold supplier partner
  omega

theorem child_cap (h : i ∈ pairs l) (step : Nat) :
    capacity l (supplier i step) = side l i ∧ capacity l (partner i step) = side l i := by
  rcases adjacent i step with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y,siblings l h] <;> exact ⟨rfl,rfl⟩

theorem Lengths.initial (i : Nat) : Lengths Account.empty i 0 0 := by
  exact ⟨rfl,rfl⟩

theorem Lengths.bump (len : Lengths a i step 0) :
    Lengths (a.bump (supplier i step)) i step 1 := by
  have ne : partner i step ≠ supplier i step := by have := adjacent i step; omega
  constructor
  · simp [Account.bump,len.draw]
  · simpa only [Account.bump,if_neg ne] using len.peer

theorem Lengths.next (len : Lengths a i step 1) : Lengths a i (step+1) 0 := by
  have swap : supplier i (step+1) = partner i step := by unfold supplier partner; omega
  have rev : partner i (step+1) = supplier i step := by unfold supplier partner; omega
  constructor
  · rw [swap,len.peer,width]; omega
  · rw [rev,len.draw,width]; omega

theorem Lengths.drawn (l : Layer) (len : Lengths a i step 1) :
    Drawn l a i (partner i step) (supplier i step) step :=
  ⟨rfl,rfl,by rw [len.draw]; omega⟩

theorem Lengths.limit (len : Lengths a i step 1) (valid : Account.Valid l a)
    (h : i ∈ pairs l) : step < 2*side l i := by
  have inner := Finset.mem_Ico.mp h
  have := adjacent i step
  have cap := valid.length (supplier i step) (by omega) (by omega)
  rw [len.draw,(child_cap h step).1] at cap
  omega

theorem Lengths.retain {e : Nat} (len : Lengths a i step e)
    (same : ∀ j, j/2 = i → b.len j = a.len j) : Lengths b i step e := by
  have := adjacent i step
  exact ⟨(same _ (by omega)).trans len.draw,(same _ (by omega)).trans len.peer⟩

#print axioms Lengths.bump
#print axioms Lengths.next
#print axioms Lengths.limit
#print axioms Lengths.retain
end Alias29.U2752.LogHeap.Meter
