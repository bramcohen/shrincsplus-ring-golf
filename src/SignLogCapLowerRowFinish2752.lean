import SignLogCapLowerSiteMove2752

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

open Signer.Scan.Attached.Route.LowerCall (Stop Again Transfer)
open Uniform2752.Digest (Place)
open OwnerMatched.Meter (moved)

open LowerFrames (count addr_nat count_le)
open OwnerMatched.Meter (stored_deep effect)
open TopSeek (stateAddr)
open TopSeek.Deep (Changed)
open TopSeek (loc incWord)
variable {i k step r : Nat}

theorem SaveSite.finish_row (p : Place) (h : Hash) (site : SaveSite l a i m s)
    (deep : i ∈ below l) (ports : TopHash.Ports s)
    (pc : s.pc = loc (seekPC l) 24) (b : Bounds l j k step r s)
    (d : Drawn l a i j k step) (len : a.len j = width step)
    (cur : a.swept i = start step + r) :
    ∃ v, r+v ≤ width step ∧ Charge l a i step r v ∧
      ((∃ t, Steps SignerLog.image s (18+4*v) (18+4*v) t ∧
        (a.scan i v).swept i = start (step+1) ∧ t.pc = seekPC l ∧ Changed s t (incWord s) ∧
        SaveSite l (a.scan i v) i m t) ∨
       (0 < v ∧ Produced l a ((a.scan i v).bump i) i v ∧
         ∃ t u, FixedSegment SignerLog.image h (fun z => z = u) s 1
           ((77+4*v)+returnCost i (a.len i)) ∧
           Changed s t (replaceWord32 (s.getMem (stateAddr s)) 1
             ((record l j (r+v)).truncate 32)) ∧ SaveResult p l (a.scan i v) i t u)) := by
  have current : Current l i a m s :=
    ⟨deep,site.arena.valid,site.free,site.ptr,site.par,ports,site.tab⟩
  have child : j = 2*i ∨ j = 2*i+1 := by have := d.peer; omega
  obtain ⟨v,le,paid,miss|hit⟩ := current.row h pc b child cur
  · obtain ⟨t,run,idx,pos,change⟩ := miss
    exact ⟨v,le,paid,.inl ⟨t,run,idx,pos,change,site.changed paid.valid change⟩⟩
  obtain ⟨pos,price,t,u,run,change,left,right,_,_,_,data⟩ := hit
  have pair := d.pair (v := v) b (by rw [len]; exact le) pos left right
  have movedSite := site.changed paid.valid change
  obtain ⟨last,path,out⟩ := movedSite.commit p data (fun _ => pair) run
  exact ⟨v,le,paid,.inr ⟨pos,price,t,last,path,change,out⟩⟩

#print axioms SaveSite.finish_row
end Alias29.U2752.LogHeap.Meter
