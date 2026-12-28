import Uniform2752JoinLinks
import OwnerLoopResult2752

/-! Execute the nested loop from any live comparison. The history
records the actual image steps including the filter. Its pre-filter
array is in replay order. The HASH count is exactly the increase in
allocated slots, even when a reused pointer fills the last position. -/

namespace Alias29.U2752.JoinAction
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinStore Uniform2752.JoinBatch
open TopBatch (Items filterCost)
open TopBatch.Next (Layout Ready turns)
open HT3.Loop (Bounds Fields Live refresh)
open OwnerLoop (History)
open OwnerMatched (Site)
open TopSeek (loc)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 20000

local instance walkEq : DecidableEq Body := Classical.typeDecidableEq _

variable {g : TopBatch.Next.Layout} {a : Model g} {s : MachineState}
  {b : Word} {r p m n i j fuel : Nat} {xs : Items} {U : List Body}

theorem lower_bound (a : Model g) (U : List Body) :
    g.r ≤ (cells a.prior U).length := by
  rw [a.align.prior,cells,List.length_append]
  exact Nat.le_add_right _ _

def Walk (a : Model g) (q : Hash) (b : Word) (r p m n fuel : Nat)
    (s : MachineState) (xs : Items) :=
  ∃ t ys blocks cycles, History q b r g p m n fuel s xs t ys blocks cycles ∧
    Points g.a a.prior a.batch ys ∧ n+blocks = (cells a.prior a.batch).length

theorem finish (site : Site b r) (pc : s.pc = loc b (r+127))
    (ready : Ready g s xs) (fields : Fields g p m n s) (q : Hash) (fuel : Nat)
    (output : Points g.a a.prior a.batch xs) (total : n = (cells a.prior a.batch).length) :
    Walk a q b r p m n fuel s xs := by
  have sep := g.frame.2.2
  have kids := g.children.2
  have slots := g.slots.2
  have bound := g.array.2
  have room := ready.size
  obtain ⟨t,run,done⟩ := OwnerBatch.filter_run site pc ready.ctl.ne ready.ctl.frame
    g.frame.1 g.frame.2.1 (by omega) ready.data.out g.array.1 ready.output.listed ready.used
    (by omega)
  exact ⟨t,xs,_,_,.finish pc ready fields run done,output,total⟩

theorem walk (q : Hash) (site : Site b r) (h : Bounds g p m)
    (left : Located g a.left) (right : Located g a.right)
    (pc : s.pc = loc b (r+85)) (v : Live g p m n s xs i j)
    (inputs : Inputs a s) (pos : Position a i j U xs)
    (count : n = (cells a.prior U).length) (le : turns g i j ≤ fuel) :
    Walk a q b r p m n fuel s xs := by
  induction fuel generalizing s xs n i j U with
  | zero =>
    have := v.cur.col
    unfold turns at le
    omega
  | succ fuel ih =>
    subst n
    obtain ⟨u,ys,k,path,limit,action,regs,frame,out⟩ := OwnerLoop.precise site pc h v
    have next := inputs.turn left right frame
    have cont : Walk a q b r p m (cells a.prior U).length fuel u ys := by
      cases progress inputs pos v.cur out with
      | done here ready fields output same =>
        exact finish site here ready fields q fuel output (by rw [same])
      | advance here live drop position same =>
        exact ih here live next position (by rw [same]) (by omega)
      | @request x here pair live drop _ _ allocate _ pending =>
        obtain ⟨z,scan,upper,run,saved,keep,exit⟩ := OwnerLoop.insert q site here pair h live
        have stay := next.insert left right h live (lower_bound a U) saved keep
        have more := pending z
        have size : (cells a.prior U).length+1 = (cells a.prior (U ++ [x])).length := by
          rw [allocate,List.length_append,List.length_singleton]
        have tail : Walk a q b r p m ((cells a.prior U).length+1) fuel z
            (refresh z xs (g.a+32*(cells a.prior U).length)) := by
          rcases exit with ⟨atNext,cur⟩ | ⟨atEnd,ready,fields,full⟩
          · exact ih atNext cur stay more size (by omega)
          · have eq : U ++ [x] = a.batch := more.order.full (more.points.length.symm.trans full)
            exact finish site atEnd ready fields q fuel (eq ▸ more.points) (by rw [size,eq])
        obtain ⟨t,zs,blocks,cycles,rest,output,total⟩ := tail
        exact ⟨t,zs,_,_,.insert here live pair run saved keep upper rest,output,by omega⟩
    obtain ⟨t,zs,blocks,cycles,rest,output,total⟩ := cont
    exact ⟨t,zs,_,_,.turn pc v path action limit regs (OwnerLoop.keep h frame) rest,output,total⟩

#print axioms walk
end
end Alias29.U2752.JoinAction
