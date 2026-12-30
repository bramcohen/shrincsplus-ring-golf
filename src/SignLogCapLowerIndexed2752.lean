import SignLogCapLowerBucket2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads (appending scanning scanPC appendPC pairPC advancePC tagPC missPC scan_call append_call)
open LogHeads.Append (parent pointer bucket Outcome)
open LogHeads.Scan (Suffix Held saved cur)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
open LowerFrames (seekPC addr)
open OwnerMatched.Meter (pending pending_label pending_bucket)
variable {l : Layer} {s t : MachineState} {j m : Nat} {a : Account}
    {x y : Word} {ans : BitVec 256}

theorem Arena.hash (base : Arena l a s) (f : TopHash.Frame s t) : Arena l a t :=
  base.above (fun _ hi => f.mem _ (.inr (by omega))) base.valid rfl

def IndexedResult (l : Layer) (j : Nat) (a : Account) (s t : MachineState) : Prop :=
  ∃ u last xs, Outcome (LogHeads.Append.loaded (appending l s)) u last xs 256 ∧
    ((t = u ∧ t.pc = missPC l ∧ t.mem = s.mem) ∨
     (t.pc = TopSeek.loc (seekPC l) 18 ∧
      u.mem = (s.setWord32 last ((s.getReg .x8).truncate 32)).mem ∧
      OwnerMatched.Written (seekPC l) (matched l) u t ∧
      Inside l j last ∧ (∃ i : Fin 128, pointer t (record l j (a.len j)+24) = BitVec.ofNat 64 i.val) ∧
      Arena l (a.bump j) t))

theorem Arena.indexed_save (base : Arena l a s) (data : TopHash.Parsed s t ans x y)
    (row : j = 2 ∨ j = 3) (free : a.len j < capacity l j)
    (tab : HT3.Matched.Table t (a.len j) m) (small : m ≤ 128)
    (slot : TopHash.slot t = record l j (a.len j)) (pair : Both l a j (x,y))
    (ptr : t.getReg .x4 = addr j) (mode : t.getReg .x7 = 0)
    (parentEq : TopHash.parent t = t.getReg .x6)
    (limit : pointer t (t.getReg .x4 + 8) = heads l j) :
    ∃ u cost, Steps SignerLog.image (pending l t) cost cost u ∧ cost ≤ 2571 ∧
      IndexedResult l j a (pending l t) u := by
  have stage := (base.hash data.toFrame).stage row free tab.space slot
    (by rw [data.left,data.right]; exact pair)
  obtain ⟨i,reg,tag,zero⟩ := pending_label l data tab small
  have headEq := pending_bucket l tab.space i reg limit
  have node : (pending l t).getReg .x4 = addr j := ptr
  have access : accessValid ((pending l t).getReg .x4 + 20) 4 = true ∧
      accessValid ((pending l t).getReg .x4 + 8) 4 = true ∧
      ((pending l t).getReg .x4).toNat < 0xc0000 := by
    rw [node]; rcases row with rfl|rfl <;> decide
  have frame : TopTwins.Frame (pending l t) := by
    constructor <;> rw [node] <;> rcases row with rfl|rfl <;> decide
  have near : parent (pending l t) = (pending l t).getReg .x6 :=
    (OwnerMatched.Meter.node l tab.space).2.trans parentEq
  obtain ⟨v,u,c,d,xs,run,bound,out,miss|saved⟩ :=
    stage.append i rfl access.1 access.2.1 near headEq free slot zero mode frame access.2.2
  · exact ⟨_,_,run,bound,_,_,_,out,.inl miss⟩
  obtain ⟨pos,write,done,inside,keep,arena⟩ := saved
  rw [slot] at tag
  exact ⟨_,_,run,bound,_,_,_,out,.inr ⟨pos,write,done,inside,⟨i,keep.trans tag⟩,arena⟩⟩

#print axioms Arena.hash
#print axioms Arena.indexed_save
end Alias29.U2752.LogHeap.Meter
