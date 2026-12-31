import SignLogCapLowerRest2752
import SignLogCapLowerUp2752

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
variable {l : Layer} {a b : Account} {s t : MachineState} {i j step r v : Nat} {x : Word}

open TopSeek (startAt first_eq)
structure AtRow (s : MachineState) (i step r : Nat) (l : Layer) : Prop where
  ptr : s.getReg .x4 = addr i
  peer : s.getReg .x8 = addr (partner i step)
  draw : s.getReg .x9 = addr (supplier i step)
  index : s.getReg .x13 = w step
  parity : s.getReg .x14 = w (step%2)
  cur : s.getReg .x16 = record l (partner i step) r

theorem nonroot (lo : 2 ≤ i) (hi : i < count l) : addr i ≠ addr 1 := by
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [addr_nat (hi.trans_le (count_le l)).le,addr_nat (by decide : 1 ≤ 1984),base,base] at h
  omega

theorem AtRow.bounds (atRow : AtRow s i step r l)
    (fs : Frames l a s) (valid : Account.Valid l a) (deep : i ∈ below l)
    (row : Scanning a s i step r x) (mode : s.getReg .x7 = 0) (root : s.getReg .x6 = addr 1) :
    Bounds l (partner i step) (supplier i step) step r s := by
  have h := Finset.mem_Ico.mp deep
  have pair : i ∈ pairs l := Finset.mem_Ico.mpr ⟨by omega,h.2⟩
  obtain ⟨draw,peer⟩ := child_cap pair step
  have := adjacent i step
  have hi : i < count l := by omega
  have j : partner i step < count l := by omega
  have k : supplier i step < count l := by omega
  refine ⟨j,k,draw.trans peer.symm,?_,row.le,mode,?_,?_,?_,?_,?_,?_,
    atRow.index,atRow.parity,atRow.cur⟩
  · rw [peer]; exact row.len.limit valid pair
  · rw [atRow.ptr,root]; exact nonroot h.1 hi
  · rw [atRow.ptr]; exact LowerFrames.frame_span hi
  · rw [atRow.peer]; exact LowerFrames.frame_span j
  · rw [atRow.draw]; exact LowerFrames.frame_span k
  · rw [startAt,atRow.peer,first_eq]; exact (fs.read _ (by omega) j).base
  · rw [startAt,atRow.draw,first_eq]; exact (fs.read _ (by omega) k).base

#print axioms AtRow.bounds
end Alias29.U2752.LogHeap.Meter
