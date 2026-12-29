import OwnerLoopChildWords2752

/-! Refine the live owner walk with a trace of every pair of child
pointers, including those stored before the scan began. Each fresh
append is adjacent to the comparison that selected its children. -/

namespace Alias29.U2752.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
open OwnerMatched (Site shift)
open HT3.Loop (Bounds Fields Keep Live refresh linkWord link_bounds)
open TopBatch (Items w read small Valid)
open TopBatch.Next (Frame Ready turns)
open Signer.Scan.Lower (children)
open Signer.Scan.Attached.Route.LowerCall.Batch (mem_of_halves)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

variable {b : Word} {r : Nat} {s t u : MachineState} {g : HT3.Loop.Layout}
  {p m n i j k fuel blocks cycles : Nat} {xs ys zs : Items} {q : Hash}

open HT3.Loop (ChildReads)

/-- The two input rows lie above the output array. -/
theorem FromLists.same {pair : Word × Word} (rows : ChildReads g s t) :
    FromLists g t pair ↔ FromLists g s pair := by
  have same (i j : Nat) (hi : i < g.m) (hj : j < g.n) :
      (w (read t (g.row i)), w (read t (g.col j))) =
      (w (read s (g.row i)), w (read s (g.col j))) := by
    obtain ⟨al,lo,up⟩ := g.left
    obtain ⟨ar,low,last⟩ := g.right
    unfold TopBatch.Next.Layout.row TopBatch.Next.Layout.col
    rw [rows _ ⟨by omega,by omega⟩ (by omega),rows _ ⟨by omega,by omega⟩ (by omega)]
  constructor
  · rintro ⟨i,hi,j,hj,eq⟩
    exact ⟨i,hi,j,hj,eq.trans (same i j hi hj)⟩
  · rintro ⟨i,hi,j,hj,eq⟩
    exact ⟨i,hi,j,hj,eq.trans (same i j hi hj).symm⟩

private theorem rows (h : Bounds g p m) (f : Keep g s t) : ChildReads g s t := by
  have := h.parent.1
  have := h.parent.2.2
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  intro a ok lo
  exact f a ok (by omega) (by omega) (by omega) (.inr lo)

theorem ChildTrace.compose {a : Nat} (first : ChildTrace g s u n a)
    (rest : ChildTrace g u t (n+a) blocks) (keep : ChildReads g s u) :
    ChildTrace g s t n (a+blocks) := by
  constructor
  · intro k lt
    exact (rest.previous k (by omega)).trans (first.previous k lt)
  intro k lo hi
  by_cases early : k < n+a
  · rw [rest.previous k early]
    exact first.fresh k lo early
  exact (FromLists.same keep).mp (rest.fresh k (by omega) (by omega))

theorem finish_linked (site : Site b r) (pc : s.pc = loc b (r+127))
    (h : Bounds g p m) (ready : Ready g s xs) (fields : Fields g p m n s)
    (cap : n ≤ g.r+g.cap) (q : Hash) (fuel : Nat) :
    ∃ t ys blocks cycles, History q b r g p m n fuel s xs t ys blocks cycles ∧
      ChildTrace g s t n blocks := by
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  have := ready.size
  obtain ⟨t,run,done⟩ := OwnerBatch.filter_run site pc ready.ctl.ne ready.ctl.frame
    g.frame.1 g.frame.2.1 (by omega) ready.data.out g.array.1 ready.output.listed ready.used
    (by omega)
  have survive := TopBatch.survivors_length xs
  have frame : Frame g s t := fun z v ne away => done.words z v ne (by omega)
  exact ⟨t,xs,_,_,.finish pc ready fields run done,ChildTrace.ordinary h cap frame⟩

theorem walk_linked (q : Hash) (site : Site b r) (pc : s.pc = loc b (r+85))
    (h : Bounds g p m) (v : Live g p m n s xs i j) (le : turns g i j ≤ fuel) :
    ∃ t ys blocks cycles, History q b r g p m n fuel s xs t ys blocks cycles ∧
      ChildTrace g s t n blocks := by
  induction fuel generalizing s xs n i j with
  | zero =>
    have := v.cur.col
    unfold turns at le
    omega
  | succ fuel ih =>
    obtain ⟨u,ys,k,st,limit,action,regs,kept,dest⟩ := step site pc h v
    have cap : n < g.r+g.cap := by
      have := v.cur.room
      have := v.limit
      omega
    have cont : ∃ t zs blocks cycles, History q b r g p m n fuel u ys t zs blocks cycles ∧
        ((u.pc = loc b r → FromLists g u (u.getReg .x17,u.getReg .x18)) →
          ChildTrace g u t n blocks) := by
      cases dest with
      | again here live drop =>
        obtain ⟨_,_,_,_,rest,trace⟩ := ih here live (by omega)
        exact ⟨_,_,_,_,rest,fun _ => trace⟩
      | done here ready fields =>
        obtain ⟨_,_,_,_,rest,trace⟩ := finish_linked site here h ready fields cap.le q fuel
        exact ⟨_,_,_,_,rest,fun _ => trace⟩
      | request here pair live right =>
        have drop := TopBatch.Next.next_col (i := i) right
        obtain ⟨z,scan,upper,run,saved,keep,exit⟩ := insert q site here pair h live
        have after : ∃ t zs blocks cycles, History q b r g p m (n+1) fuel
            z (refresh z xs (g.a+32*n)) t zs blocks cycles ∧ ChildTrace g z t (n+1) blocks := by
          rcases exit with ⟨next,cur⟩ | ⟨next,ready,fields,_⟩
          · exact ih next cur (by omega)
          · exact finish_linked site next h ready fields cap q fuel
        obtain ⟨t,zs,_,_,rest,trace⟩ := after
        refine ⟨t,zs,_,_,.insert here live pair run saved keep upper rest,?_⟩
        intro picked
        obtain ⟨prior,new⟩ := saved.links h live pair
        have append : ChildTrace g u z n 1 := by
          refine ⟨prior,?_⟩
          intro k lo hi
          have : k = n := by omega
          rw [this,new]
          exact picked here
        simpa only [Nat.add_comm 1] using append.compose trace (rows h keep.frame)
    obtain ⟨t,zs,_,_,rest,trace⟩ := cont
    have observed := rest.turn_reads site pc v st action
    have keep := rows h kept.frame
    have picked : u.pc = loc b r → FromLists g u (u.getReg .x17,u.getReg .x18) := by
      intro call
      obtain ⟨left,right,x,y⟩ := observed.request call
      exact (FromLists.same keep).mpr ⟨i,left,j,right,Prod.ext x y⟩
    have same := ChildTrace.ordinary h cap.le observed.frame
    exact ⟨t,zs,_,_,.turn pc v st action limit regs kept rest,
      by simpa only [Nat.zero_add] using same.compose (trace picked) keep⟩

#print axioms ChildTrace.compose
#print axioms walk_linked

end Alias29.U2752.OwnerLoop
