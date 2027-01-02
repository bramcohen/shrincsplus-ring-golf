import OwnerLoopStep2752
import OwnerLoopInsert2752
import OwnerBatch2752

/-! Record each real comparison or row reset, each HASH reply under
the same hash function and the exact filtering pass. -/

namespace Alias29.U2752.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
open OwnerMatched (Site shift)
open HT3.Loop (Bounds Fields Keep Live ordinary refresh)
open TopBatch (Items w read small)
open TopBatch.Next (Cursor Ready turns clob)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {b : Word} {r : Nat} {s t u : MachineState} {g : HT3.Loop.Layout}
variable {p m n i j k fuel : Nat} {xs ys zs : Items}

open TopBatch (filterCost survivors)
variable {q : Hash} {blocks cycles : Nat}

inductive History (q : Hash) (b : Word) (r : Nat) (g : HT3.Loop.Layout) (p m : Nat) :
    Nat → Nat → MachineState → Items → MachineState → Items → Nat → Nat → Prop where
  | finish {n fuel : Nat} {s t : MachineState} {xs : Items}
      (pc : s.pc = loc b (r+127)) (ready : Ready g s xs) (fields : Fields g p m n s)
      (run : Steps Signer.image s (filterCost s g.f xs) (filterCost s g.f xs) t)
      (exit : TopBatch.FilteredAt (loc b (r+79)) b s t g.f g.d xs) :
      History q b r g p m n fuel s xs t xs 0 (filterCost s g.f xs)
  | turn {n fuel i j k blocks cycles : Nat} {s u t : MachineState} {xs ys zs : Items}
      (pc : s.pc = loc b (r+85)) (live : Live g p m n s xs i j)
      (run : Steps Signer.image s (k+guardCost g s j) (k+guardCost g s j) u)
      (action : TopBatch.Next.Action g s xs i j ys k)
      (limit : k ≤ 7*g.r+16) (regs : RegsPreserved clob s u) (kept : Kept g s u)
      (rest : History q b r g p m n fuel u ys t zs blocks cycles) :
      History q b r g p m n (fuel+1) s xs t zs blocks (k+guardCost g s j+cycles)
  | insert {n fuel i j k blocks cycles : Nat} {s u t : MachineState} {xs ys : Items}
      (pc : s.pc = loc b r) (live : Live g p m n s xs i j) (pair : TopHash.PairReady s)
      (run : Run q s u 1 (60+(k+6)+HT3.Matched.writeCost s))
      (saved : Appended q b r s u n m) (kept : Kept g s u) (limit : k ≤ 7*n+2)
      (rest : History q b r g p m (n+1) fuel u (refresh u xs (g.a+32*n)) t ys blocks cycles) :
      History q b r g p m n fuel s xs t ys (blocks+1) (60+(k+6)+HT3.Matched.writeCost s+cycles)

theorem History.run (tr : History q b r g p m n fuel s xs t ys blocks cycles) :
    Run q s t blocks cycles := by
  induction tr with
  | finish _ _ _ run _ => exact Run.steps q run
  | turn _ _ run _ _ _ _ _ ih => simpa only [Nat.zero_add] using (Run.steps q run).trans ih
  | insert _ _ _ run _ _ _ _ ih =>
    rw [Nat.add_comm _ 1]
    exact run.trans ih

theorem finish (site : Site b r) (pc : s.pc = loc b (r+127))
    (ready : Ready g s xs) (fields : Fields g p m n s) (q : Hash) (fuel : Nat) :
    ∃ t ys blocks cycles, History q b r g p m n fuel s xs t ys blocks cycles := by
  have sep := g.frame.2.2
  have kids := g.children.2
  have slots := g.slots.2
  have bound := g.array.2
  have room := ready.size
  obtain ⟨t,run,done⟩ := OwnerBatch.filter_run site pc ready.ctl.ne ready.ctl.frame
    g.frame.1 g.frame.2.1 (by omega) ready.data.out g.array.1 ready.output.listed ready.used
    (by omega)
  exact ⟨t,xs,_,_,.finish pc ready fields run done⟩

/-- A comparison, including a newly stored record, always consumes
one turn. A right-list exhaustion consumes a separate turn. -/
theorem walk (q : Hash) (site : Site b r) (pc : s.pc = loc b (r+85))
    (h : Bounds g p m) (v : Live g p m n s xs i j) (le : turns g i j ≤ fuel) :
    ∃ t ys blocks cycles, History q b r g p m n fuel s xs t ys blocks cycles := by
  induction fuel generalizing s xs n i j with
  | zero =>
    have := v.cur.col
    unfold turns at le
    omega
  | succ fuel ih =>
    obtain ⟨u,ys,k,st,limit,action,regs,kept,dest⟩ := step site pc h v
    have cont : ∃ t zs blocks cycles, History q b r g p m n fuel u ys t zs blocks cycles := by
      cases dest with
      | again here live drop => exact ih here live (by omega)
      | done here ready fields => exact finish site here ready fields q fuel
      | request here pair live right =>
        have drop := TopBatch.Next.next_col (i := i) right
        obtain ⟨z,scan,upper,run,saved,keep,exit⟩ := insert q site here pair h live
        have after : ∃ t zs blocks cycles, History q b r g p m (n+1) fuel
            z (refresh z xs (g.a+32*n)) t zs blocks cycles := by
          rcases exit with ⟨next,cur⟩ | ⟨next,ready,fields,_⟩
          · exact ih next cur (by omega)
          · exact finish site next ready fields q fuel
        obtain ⟨t,zs,_,_,rest⟩ := after
        exact ⟨t,zs,_,_,.insert here live pair run saved keep upper rest⟩
    obtain ⟨t,zs,_,_,rest⟩ := cont
    exact ⟨t,zs,_,_,.turn pc v st action limit regs kept rest⟩

end Alias29.U2752.OwnerLoop
