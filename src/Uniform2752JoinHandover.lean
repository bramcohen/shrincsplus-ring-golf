import Uniform2752JoinCleanFull

/-! A completed nonroot internal batch supplies the same parent interface
as a completed tip. In particular, reusing slots never permutes labels. -/

namespace Alias29.U2752.JoinLive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinStore Uniform2752.JoinBatch
open JoinAction (Model Inputs ChildOutput slots)
open JoinRecover (Child)
open JoinBand (Data Stored)
open TopBatch (Items survivors read)
open TopBatch.Next (Layout)
open HT3.Loop (Bounds)
open OwnerMatched (Site)
open TopSeek (loc)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

local instance parentEq : DecidableEq Body := Classical.typeDecidableEq _

variable {g : TopBatch.Next.Layout} {a : Model g} {s t : MachineState} {q : Hash}
  {b : Word} {r p m blocks cycles : Nat} {ys : Items}

def child (a : Model g) : Child := ⟨g.a,a.prior,a.batch,a.value,a.align.safe⟩

private theorem clear (xs : Items) (zero : ∀ ptr val, (ptr,val) ∈ xs → val = 0) :
    survivors xs = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨ptr,val⟩ := x
    have h := zero ptr val (by simp)
    subst val
    exact congrArg (ptr :: ·) (ih fun i j mem => zero i j (List.mem_cons_of_mem _ mem))

theorem ordered (h : Bounds g p m) (done : OwnerLoop.Batch q b r g p m s t ys blocks cycles)
    (points : Points g.a a.prior a.batch ys)
    (count : g.r+blocks = (cells a.prior a.batch).length)
    (stored : Stored t g.a m a.value (cells a.prior a.batch)) :
    ChildOutput t g.d (child a) m ∧ read t (g.f+52) = g.d+4*a.batch.length := by
  have room : g.a+32*(cells a.prior a.batch).length ≤ 2^24 := by
    have := g.array.2
    exact (size h _ (by rw [← count];exact Nat.add_le_add_left done.count _)).trans (by omega)
  have fields := stored.fields h.aligned.2 room
  have eq : survivors ys = ys.map Prod.fst := by
    apply clear
    intro ptr val mem
    obtain ⟨k,hk,rfl⟩ := points.valid (p := ptr) (List.mem_map.mpr ⟨(ptr,val),mem,rfl⟩)
    exact (done.current _ _ mem).2.2.2.symm.trans (fields k hk).2
  have out := done.output
  rw [eq,show ys.map Prod.fst = addresses g.a a.prior a.batch from points] at out
  refine ⟨⟨out,fun k hk => (fields k hk).1⟩,?_⟩
  rw [done.used,eq,List.length_map,points.length]

theorem handoff (cfg : Config a q) (site : Site b r) (pc : s.pc = loc b (r+60))
    (h : HT3.Loop.Input g p m s) (data : Inputs a s) (wire : Wire cfg s)
    (prior : Stored s g.a m a.value a.prior) :
    ∃ t ys blocks cycles, OwnerLoop.Run q s t blocks cycles ∧
      OwnerLoop.Batch q b r g p m s t ys blocks cycles ∧
      g.r+blocks = (slots (child a)).length ∧
      ChildOutput t g.d (child a) m ∧ read t (g.f+52) = g.d+4*a.batch.length ∧
      JoinPick.Linked t g.a m a.left a.right a.value (slots (child a)) := by
  obtain ⟨t,ys,k,c,run,done,points,count,stored⟩ :=
    OwnerLoop.Clean.ordered_full cfg site pc h data wire prior
  obtain ⟨out,used⟩ := ordered h.toBounds done points count stored.stored
  exact ⟨t,ys,k,c,run,done,count,out,used,stored⟩

#print axioms handoff
end
end Alias29.U2752.JoinLive
