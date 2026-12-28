import Uniform2752JoinTurn
import Uniform2752JoinArrays

/-! Interpret an actual right_out transition against the remaining
replay order. A HASH request keeps the two actual input registers and
defers the pointer append until the store has completed. -/

namespace Alias29.U2752.JoinAction
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinClean (Value pack agree)
open Uniform2752.JoinStore Uniform2752.JoinBatch
open JoinRecover (Child PairAt)
open TopBatch (Items)
open TopBatch.Next (Layout Cursor Ready turns next_col next_row)
open HT3.Loop (Live Fields refresh refresh_pointers)
open TopSeek (loc)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

local instance modelEq : DecidableEq Body := Classical.typeDecidableEq _

structure Model (g : TopBatch.Next.Layout) where
  left : Child
  right : Child
  mod : Nat
  prior : List Body
  value : Body → Value
  align : Aligned g (values left) (values right) (agree mod) pack value prior

variable {g : TopBatch.Next.Layout}

def Model.batch (a : Model g) :=
  goal (values a.left) (values a.right) (agree a.mod) pack g.cap

structure Inputs (a : Model g) (s : MachineState) : Prop where
  left : ChildOutput s g.l a.left a.mod
  right : ChildOutput s g.q a.right a.mod
  old : Old g s a.left a.right a.prior

structure Position (a : Model g) (i j : Nat) (U : List Body) (xs : Items) : Prop where
  order : At (values a.left) (values a.right) (agree a.mod) pack g.cap i j U
  points : Points g.a a.prior U xs

inductive Progress (a : Model g) (b : Word) (r p m i j : Nat)
    (U : List Body) (xs : Items) (t : MachineState) : Items → Prop where
  | done {ys : Items} (pc : t.pc = loc b (r+127)) (ready : Ready g t ys)
      (fields : Fields g p m (cells a.prior U).length t)
      (output : Points g.a a.prior a.batch ys)
      (same : cells a.prior a.batch = cells a.prior U) :
      Progress a b r p m i j U xs t ys
  | advance {ys : Items} {i' j' : Nat} {P : List Body}
      (pc : t.pc = loc b (r+85)) (live : Live g p m (cells a.prior U).length t ys i' j')
      (drop : turns g i' j'+1 = turns g i j)
      (position : Position a i' j' P ys) (same : cells a.prior P = cells a.prior U) :
      Progress a b r p m i j U xs t ys
  | request {x : Body} (pc : t.pc = loc b r) (pair : TopHash.PairReady t)
      (live : Live g p m (cells a.prior U).length t xs i (j+1))
      (drop : turns g i (j+1)+1 = turns g i j)
      (physical : PairAt a.left a.right x (t.getReg .x17) (t.getReg .x18))
      (fresh : x ∉ a.prior)
      (allocate : cells a.prior (U ++ [x]) = cells a.prior U ++ [x])
      (distinct : ((cells a.prior U ++ [x]).map a.value).Nodup)
      (next : ∀ v, Position a i (j+1) (U ++ [x])
        (refresh v xs (g.a+32*(cells a.prior U).length))) :
      Progress a b r p m i j U xs t xs

variable {a : Model g} {s t : MachineState} {b : Word} {r p m i j : Nat}
  {xs ys : Items} {U : List Body}

theorem progress (inputs : Inputs a s) (pos : Position a i j U xs)
    (c : Cursor g s xs i j)
    (out : OwnerLoop.Outcome b r g p m (cells a.prior U).length s t xs i j ys) :
    Progress a b r p m i j U xs t ys := by
  have rows := a.align.rows
  have cols := a.align.cols
  have prior := a.align.prior
  have safe := a.align.safe
  have li : i < (values a.left).length := rows ▸ c.row
  have room : U.length < g.cap := pos.points.length ▸ c.room
  have cmp := comparisons c inputs.left.array inputs.right.array inputs.old
  cases out with
  | last endRow endList here ready fields =>
    have eq : U = a.batch := pos.order.last (endRow.trans cols) (endList.trans rows)
    exact .done here ready fields (eq ▸ pos.points) (by rw [eq])
  | reset endRow more here live =>
    exact .advance here live (next_row endRow more)
      ⟨pos.order.reset (endRow.trans cols) (rows ▸ more),pos.points⟩ rfl
  | skip lt ne here live =>
    have rj : j < (values a.right).length := cols ▸ lt
    have miss := Bool.eq_false_iff.mpr (fun yes => ne ((cmp.test li rj).mpr yes))
    exact .advance here live (next_col lt) ⟨pos.order.skip li rj miss,pos.points⟩ rfl
  | issue lt query none here pair live left right _ =>
    have rj : j < (values a.right).length := cols ▸ lt
    have next := pos.order.take li rj ((cmp.test li rj).mp query.equal) room
    have miss : pack (values a.left)[i] (values a.right)[j] ∉ a.prior := by
      intro mem
      obtain ⟨k,hk,e⟩ := List.getElem_of_mem mem
      exact (none k (prior.symm ▸ hk)).2 ((cmp.lookup li rj query k hk).mpr e)
    have fresh (v : MachineState) := pos.points.insert safe next.prefix miss
      (refresh_pointers v xs (g.a+32*(cells a.prior U).length))
    refine .request here pair live (next_col lt) ?_ miss (fresh s).2.1 (fresh s).2.2
      (fun v => ⟨next,(fresh v).1⟩)
    rw [left,right]
    exact query_pair inputs.left.array inputs.right.array li rj query
  | @reuse u z lt query old hit exit =>
    have rj : j < (values a.right).length := cols ▸ lt
    have next := pos.order.take li rj ((cmp.test li rj).mp query.equal) room
    have eq := (cmp.lookup li rj query _ (prior ▸ old)).mp hit
    have append := pos.points.reuse safe next.prefix (prior ▸ old) eq
      (ys := TopBatch.Next.extend g u xs z) (by simp [TopBatch.Next.extend,TopBatch.singleton])
    rcases exit with ⟨here,live⟩ | ⟨here,ready,fields,full⟩
    · exact .advance here live (next_col lt) ⟨next,append.1⟩ append.2
    · have finish := next.full (append.1.length.symm.trans full)
      exact .done here ready fields (by rw [Model.batch,← finish];exact append.1)
        (by rw [Model.batch,← finish,append.2])

#print axioms progress
end
end Alias29.U2752.JoinAction
