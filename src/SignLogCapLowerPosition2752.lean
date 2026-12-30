import SignLogCapLowerStack2752
import SignLogCapLowerUntil2752
import SignLogCapLowerCycle2752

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

structure Returning (l : Layer) (a : Account) (s : MachineState) (i d step : Nat) : Prop where
  path : Stack l a s i d
  inner : i ∈ pairs l
  rows : Others l a s i
  pc : s.pc = TopSeek.loc (seekPC l) 18
  ptr : s.getReg .x4 = addr (supplier i step)
  ctrl : Control s i step 0
  len : Lengths a i step 1
  lower : 2 ≤ i → a.swept i = start step ∧ a.len i < capacity l i
  label : i = 1 → ∃ z : Fin 128,
    pointer s (record l (supplier i step) (step/2)+24) = w z.val

inductive Point (l : Layer) (a : Account) (s : MachineState) : Nat → Prop where
  | fresh {step : Nat} : AllRows l a s → s.pc = seekPC l → RootFresh s 0x92040 step →
      Lengths a 1 step 0 → Point l a s 38
  | seek {i d : Nat} : Stack l a s i (d+1) → AllRows l a s → s.pc = seekPC l →
      s.getReg .x4 = addr i → Point l a s (64*(d+1))
  | leaf {i d : Nat} : Stack l a s i (d+1) → AllRows l a s → s.pc = tipPC l →
      s.getReg .x4 = addr i → count l/2 ≤ i → a.len i < capacity l i →
      Point l a s (64*(d+1)+6)
  | down {i d step : Nat} : Stack l a s i (d+1) → AllRows l a s → s.pc = seekPC l →
      s.getReg .x4 = addr i → i ∈ below l → a.len i < capacity l i →
      Idle a s i step → Point l a s (64*(d+1)+34)
  | scan {i d step r : Nat} {x : Word} : Stack l a s i (d+1) → Others l a s i →
      s.pc = TopSeek.loc (seekPC l) 24 → i ∈ below l → a.len i < capacity l i →
      Scanning a s i step r x → AtRow s i step r l → Point l a s (64*(d+1)+16)
  | back {i d step : Nat} : Returning l a s i d step → Point l a s (64*d)

def Suspended (p : Place) (l : Layer) (a : Account) (s : MachineState) :=
  AllRows l a s ∧ ∃ step xs z, Lengths a 1 step 1 ∧
    Pending p l step (partner 1 step) (a.len (partner 1 step)) (supplier 1 step)
      (a.len (supplier 1 step)) s xs z

def Entry (p : Place) (l : Layer) : Invariant :=
  fun s b o => ∃ a q, Core l a s ∧ b = blocksLeft l a ∧ o = remaining l a q ∧
    (Point l a s q ∨ (q = 38 ∧ Suspended p l a s))

def Finish (h : Hash) (p : Place) (l : Layer) (a : Account) (s : MachineState) (q : Nat) :=
  Until h p l (Entry p l) s (blocksLeft l a) (remaining l a q)

def Smaller (h : Hash) (p : Place) (l : Layer) (fuel : Nat) :=
  ∀ {b u k}, Core l b u → Point l b u k → remaining l b k < fuel → Finish h p l b u k

end Alias29.U2752.LogHeap.Meter
