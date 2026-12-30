import SignLogCapLowerArena2752
import SignLogCapLowerEffect2752
/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
open LowerFrames (count seekPC)
open OwnerMatched.Meter (pending resumed)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

open LogHeads.Append (pointer)
open OwnerMatched.Meter (effect moved)
variable {l : Layer} {s t u : MachineState} {a : Account} {i j m n : ℕ}
    {ps : Fin 128 → List Word} {ends : Fin 128 → Word}

theorem Resident.before (bank : Resident l j n s ps ends)
    (keep : ∀ x : Word, 0xc0000 ≤ x.toNat → x.toNat < (lists l (j+1)).toNat →
      t.getMem x = s.getMem x) : Resident l j n t ps ends := by
  have same (x : Word) (here : Inside l j x) : pointer t x = pointer s x := by
    have lo := (list_span bank.valid.le).1.trans here.lo
    have hi := here.hi
    rw [pointer,pointer,WordMem.getWord32_eq,WordMem.getWord32_eq,keep]
    all_goals rw [alignToDword_toNat]; omega
  refine ⟨bank.row,bank.size,bank.bank.frame (fun k => same _ (inside_head bank.row k)) ?_,bank.len⟩
  exact fun _ hx => same _ ((room_live bank.valid bank.size hx).inside bank.valid)

theorem Arena.deep (base : Arena l a s) (lo : 4 ≤ i) (hi : i < count l)
    (free : a.len i < capacity l i) (tab : HT3.Matched.Table s (a.len i) m)
    (start : TopHash.start s = lists l i) (slot : TopHash.slot s = record l i (a.len i))
    (low : (s.getReg .x4).toNat < 0xc0000) (zero : s.getReg .x7 = 0)
    (f : TopHash.Frame s t)
    (pair : i < count l / 2 → Both l a i (t.getReg .x17,t.getReg .x18))
    (out : OwnerMatched.Scanned (seekPC l) (matched l) (resumed l (pending l t)) u (a.len i)) :
    Arena l (a.bump i) u := by
  have reg := f.regs .x4 (by decide)
  have same : TopHash.start t = lists l i := by
    rw [← start,TopHash.start,TopHash.start,reg,f.mem _ (.inr tab.space.nodeFrame.lo)]
  refine ⟨(base.toForest.hash f).after_scan (by omega) hi free (moved tab f) same
    ((tab.space.move f).2.1.trans slot) (by rw [reg]; exact low) pair out,?_⟩
  intro j row
  have less : j < i := by omega
  obtain ⟨ps,ends,bank⟩ := base.indexed j row
  have len : (a.bump i).len j = a.len j := by simp [Account.bump,less.ne]
  rw [len]
  refine ⟨_,_,bank.before ?_⟩
  intro x high upper
  have bound := upper.trans_le (monotone less hi.le)
  apply (effect tab zero f out).mem _ (.inr (by omega))
  · intro e; rw [e] at high; omega
  · rw [start]; exact .inl bound

#print axioms Resident.before
#print axioms Arena.deep
end Alias29.U2752.LogHeap.Meter
