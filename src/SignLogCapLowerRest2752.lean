import SignLogCapLowerControl2752
import SignLogCapLowerCharge2752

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

structure Idle (a : Account) (s : MachineState) (i step : Nat) : Prop where
  ctrl : Control s i step 0
  len : Lengths a i step 0
  index : a.swept i = start step

structure Scanning (a : Account) (s : MachineState) (i step r : Nat) (x : Word) : Prop where
  ctrl : Control s i step x
  len : Lengths a i step 1
  index : a.swept i = start step + r
  le : r ≤ width step

def Rest (l : Layer) (a : Account) (s : MachineState) (i : Nat) :=
  (∃ step, Idle a s i step) ∨
  (∃ step r, Scanning a s i step r (record l (partner i step) r))

theorem Rest.move (row : Rest l a s i)
    (same : t.getMem (addr i+24) = s.getMem (addr i+24))
    (lens : ∀ j, j/2 = i → b.len j = a.len j)
    (index : b.swept i = a.swept i) : Rest l b t i := by
  rcases row with ⟨d,idle⟩ | ⟨d,k,live⟩
  · exact .inl ⟨d,idle.ctrl.move same,idle.len.retain lens,index.trans idle.index⟩
  · exact .inr ⟨d,k,live.ctrl.move same,live.len.retain lens,index.trans live.index,live.le⟩

theorem Idle.back (row : Idle a s i step)
    (same : t.getMem (addr i+24) = s.getMem (addr i+24)) :
    Scanning (a.bump (supplier i step)) t i step 0 0 :=
  ⟨row.ctrl.move same,row.len.bump,row.index,Nat.zero_le _⟩

theorem Scanning.exhaust (row : Scanning a s i step r x) (valid : Account.Valid l a)
    (h : i ∈ pairs l) (ptr : s.getReg .x4 = addr i) (idx : s.getReg .x13 = w step)
    (next : (a.scan i v).swept i = start (step+1)) (chg : Changed s t (incWord s)) :
    Idle (a.scan i v) t i (step+1) :=
  ⟨control_next ptr idx (row.len.small valid h) chg,row.len.next.retain (fun _ _ => rfl),next⟩

theorem Scanning.match_cursor (row : Scanning a s i step r x)
    (valid : Account.Valid l a) (h : i ∈ pairs l) (ptr : s.getReg .x4 = addr i)
    (le : r+v ≤ width step) (price : Charge l a i step r v)
    (chg : Changed s t (replaceWord32 (s.getMem (stateAddr s)) 1
      ((record l (partner i step) (r+v)).truncate 32))) :
    Rest l (a.scan i v) t i := by
  have z := Finset.mem_Ico.mp h
  have := adjacent i step
  have hi : partner i step < count l := by omega
  have n := valid.length _ (by omega : 2 ≤ partner i step) hi
  rw [row.len.peer] at n
  have small := (cursor_room hi (le.trans n)).1
  exact .inr ⟨step,r+v,row.ctrl.saved ptr small chg,row.len.retain (fun _ _ => rfl),
    price.index.trans (Nat.add_assoc ..),le⟩

#print axioms Rest.move
#print axioms Idle.back
#print axioms Scanning.exhaust
#print axioms Scanning.match_cursor
end Alias29.U2752.LogHeap.Meter
