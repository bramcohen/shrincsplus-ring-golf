import Uniform2752JoinWalk
import Uniform2752JoinMove
import Uniform2752JoinScan

/-! Carry the actual decoded records through the replay loop and filter.
A comparison can reuse a pointer without extending the allocation. -/

namespace Alias29.U2752.JoinLive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinStore Uniform2752.JoinBatch
open TopBatch (Items filterCost)
open TopBatch.Next (Layout Ready turns)
open HT3.Loop (Bounds Fields Live refresh)
open JoinAction (Model Inputs Located Position lower_bound progress)
open JoinBand (Stored Band)
open OwnerLoop (History)
open OwnerMatched (Site)
open TopSeek (loc)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 20000

local instance carryEq : DecidableEq Body := Classical.typeDecidableEq _

variable {g : TopBatch.Next.Layout} {a : Model g} {s : MachineState}
  {b : Word} {r p m n i j fuel : Nat} {xs : Items} {U : List Body}

variable {q : Hash} {cfg : Config a q}

theorem State.change {V : List Body} (h : State cfg m s U)
    (e : cells a.prior V = cells a.prior U) : State cfg m s V := by
  exact ⟨h.wire,by rw [e];exact h.stored⟩

def Walk (cfg : Config a q) (b : Word) (r p m n fuel : Nat)
    (s : MachineState) (xs : Items) :=
  ∃ t ys blocks cycles, History q b r g p m n fuel s xs t ys blocks cycles ∧
    Points g.a a.prior a.batch ys ∧ n+blocks = (cells a.prior a.batch).length ∧
    JoinPick.Linked t g.a m a.left a.right a.value (cells a.prior a.batch)

theorem finish (site : Site b r) (pc : s.pc = loc b (r+127))
    (ready : Ready g s xs) (fields : Fields g p m n s)
    (h : Bounds g p m) (state : State cfg m s a.batch) (fuel : Nat)
    (output : Points g.a a.prior a.batch xs) (total : n = (cells a.prior a.batch).length) :
    Walk cfg b r p m n fuel s xs := by
  have sep := g.frame.2.2
  have kids := g.children.2
  have slots := g.slots.2
  have bound := g.array.2
  have room := ready.size
  obtain ⟨t,run,done⟩ := OwnerBatch.filter_run site pc ready.ctl.ne ready.ctl.frame
    g.frame.1 g.frame.2.1 (by omega) ready.data.out g.array.1 ready.output.listed ready.used
    (by omega)
  have len := output.length
  have cap : (cells a.prior a.batch).length ≤ g.r+g.cap := by
    rw [a.align.prior,cells,List.length_append]
    apply Nat.add_le_add_left
    exact (List.length_filter_le _ _).trans (len ▸ room)
  have band : Band s t g.a g.d :=
    fun z lo hi v => done.words z v (by omega) (.inl (by omega))
  exact ⟨t,xs,_,_,.finish pc ready fields run done,output,total,
    state.stored.band band (by omega) h.aligned.2 (size h _ cap)⟩

theorem walk (cfg : Config a q) (site : Site b r) (h : Bounds g p m)
    (pc : s.pc = loc b (r+85)) (v : Live g p m n s xs i j)
    (state : State cfg m s U) (inputs : Inputs a s) (pos : JoinAction.Position a i j U xs)
    (count : n = (cells a.prior U).length) (le : turns g i j ≤ fuel) :
    Walk cfg b r p m n fuel s xs := by
  induction fuel generalizing s xs n i j U with
  | zero =>
    have := v.cur.col
    unfold turns at le
    omega
  | succ fuel ih =>
    subst n
    obtain ⟨u,ys,k,path,limit,action,regs,frame,out⟩ := OwnerLoop.precise site pc h v
    have next := inputs.turn cfg.left cfg.right frame
    have moved := state.turn h (v.limit.trans (Nat.add_le_add_left v.cur.room.le _)) frame
    have cont : Walk cfg b r p m (cells a.prior U).length fuel u ys := by
      cases progress inputs pos v.cur out with
      | done here ready fields output same =>
        exact finish site here ready fields h (moved.change same) fuel output (by rw [same])
      | advance here live drop position same =>
        exact ih here live (moved.change same) next position (by rw [same]) (by omega)
      | @request x here pair live drop physical _ allocate distinct pending =>
        obtain ⟨z,scan,upper,run,saved,keep,⟨w,ins,used,preserve⟩,exit⟩ :=
          OwnerLoop.append_exact q site here pair h live
        have written := moved.insert h live physical pair allocate distinct keep ins used preserve
        have stay := next.insert cfg.left cfg.right h live (lower_bound a U) saved keep
        have more := pending z
        have size : (cells a.prior U).length+1 = (cells a.prior (U ++ [x])).length := by
          rw [allocate,List.length_append,List.length_singleton]
        have tail : Walk cfg b r p m ((cells a.prior U).length+1) fuel z
            (refresh z xs (g.a+32*(cells a.prior U).length)) := by
          rcases exit with ⟨atNext,cur⟩ | ⟨atEnd,ready,fields,full⟩
          · exact ih atNext cur written stay more size (by omega)
          · have eq : U ++ [x] = a.batch := more.order.full (more.points.length.symm.trans full)
            exact finish site atEnd ready fields h (eq ▸ written) fuel (eq ▸ more.points) (by rw [size,eq])
        obtain ⟨t,zs,blocks,cycles,rest,output,total,stored⟩ := tail
        exact ⟨t,zs,_,_,.insert here live pair run saved keep upper rest,output,by omega,stored⟩
    obtain ⟨t,zs,blocks,cycles,rest,output,total,stored⟩ := cont
    exact ⟨t,zs,_,_,.turn pc v path action limit regs (OwnerLoop.keep h frame) rest,output,total,stored⟩

#print axioms walk
end
end Alias29.U2752.JoinLive
