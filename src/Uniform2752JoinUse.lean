import Uniform2752JoinRecord
import Uniform2752JoinInputs

/-! The USE block writes the new record's address and USED.
Its two writes preserve everything in the record allocation. -/

namespace Alias29.U2752.JoinBand
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinClean (Value decode)
open TopHash (slot start)
open TopBatch (w read small Items)
open TopBatch.Next (Layout)
open HT3.Loop (Bounds Live)
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 13000

variable {g : TopBatch.Next.Layout} {b : Word} {r p m n i j : Nat} {s u t : MachineState}
  {xs : Items} {ans : BitVec 256}

theorem use_band (h : Bounds g p m) (v : Live g p m n s xs i j)
    (data : OwnerMatched.Inserted b r s u ans n m)
    (saved : TopCombine.Saved u t (slot s)) : Band u t g.a g.d := by
  have table := (v.table h).1
  have frame := (data.regs .x4 (by decide)).trans v.cur.ready.ctl.frame
  have cursor := (OwnerLoop.cursors table data).1
  have upper := g.array.2
  have bound := g.slots.2
  have kids := g.frame.2.2
  have startBound := g.children.2
  have valid := v.cur.valid.2
  have later : g.d ≤ g.pos xs := Nat.le_add_right _ _
  intro z lo hi val
  have keep := saved.keep (w z) (by rw [small (by omega)];exact val.1)
  rw [cursor,v.cur.ready.position,frame,show w g.f+52 = w (g.f+52) from bv_ofNat_add _ _] at keep
  apply congrArg BitVec.toNat
  apply keep
  · rw [Ne,← BitVec.toNat_inj,small (by omega),small (by omega)];omega
  · rw [Ne,← BitVec.toNat_inj,small (by omega),small (by omega)];omega

theorem base (h : Bounds g p m) (v : Live g p m n s xs i j) : start s = w g.a := by
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  rw [HT3.Loop.startRead s g.f h.aligned.1 (by omega) v.cur.ready.ctl.frame,
    v.cur.ready.data.start]

theorem Stored.use {A : List Body} {value : Body → Value} {x : Body} {T : Tree} {k : Nat}
    (prior : Stored s g.a m value A) (h : Bounds g p m)
    (v : Live g p m A.length s xs i j) (inner : k < leaves T.layer)
    (eq : decode T k ans = value x) (unique : ((A ++ [x]).map value).Nodup)
    (ins : OwnerMatched.Inserted b r s u ans A.length m)
    (saved : TopCombine.Saved u t (slot s))
    (keep : (∀ z < A.length, ¬ HT3.Matched.equal s ans z) → JoinExtend.Kept s u) :
    Stored t g.a m value (A ++ [x]) := by
  obtain ⟨table,endEq,room⟩ := v.table h
  have written := (prior.write (base h v) endEq table inner eq unique ins keep).1
  have := g.array.2
  refine (use_band h v ins saved).stored (by omega) h.aligned.2 ?_ written
  rw [List.length_append,List.length_singleton]
  omega

#print axioms Stored.use
end Alias29.U2752.JoinBand
