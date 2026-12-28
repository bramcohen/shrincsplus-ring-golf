import Uniform2752JoinLinked
import Uniform2752JoinWire

/-! Replay stores both links of a freshly allocated pair. The USE block
and filter preserve them along with the value and label. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinClean (Value decode)
open JoinBand (Band Stored)
open Uniform2752.JoinClean (node_inj)
open JoinRecover (Child PairAt)
open HT3.Matched (equal)
open TopHash (slot start)
open TopBatch (w read small Items)
open TopBatch.Next (Layout)
open HT3.Loop (Bounds Live)
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 13000

variable {g : TopBatch.Next.Layout} {b : Word} {r p m n i j : Nat} {s u t : MachineState}
  {xs : Items} {ans : BitVec 256}

variable {l r' : Child} {A : List Body} {value : Body → Value}

theorem of_old (h : JoinAction.Old g s l r' A) (al : g.a%8 = 0)
    (room : g.a+32*A.length ≤ 2^24) : Links s g.a l r' A := by
  intro i hi
  let p := w (g.a+32*i)+16
  have pos : p.toNat = g.a+32*i+16 := by
    have e : (w (g.a+32*i)).toNat = g.a+32*i := small (by omega)
    unfold p
    rw [BitVec.toNat_add_of_lt (by change (w (g.a+32*i)).toNat + 16 < 2^64;omega),e]
    rfl
  have align : p.toNat%8 = 0 := by omega
  have item := h i hi
  rw [show g.a+32*i+20 = p.toNat+4 by omega,← pos,JoinBand.low s p align,JoinBand.high s p align] at item
  exact item

theorem Linked.band {a d : Nat} (h : Linked s a m l r' value A) (f : Band s t a d)
    (lim : d ≤ 2^24) (al : a%8 = 0) (room : a+32*A.length ≤ d) :
    Linked t a m l r' value A :=
  ⟨f.stored lim al room h.stored,h.links.move f lim al room⟩

theorem Linked.use {x : Body} {T : Tree} {k : Nat}
    (prior : Linked s g.a m l r' value A) (h : Bounds g p m)
    (v : Live g p m A.length s xs i j) (inner : k < leaves T.layer)
    (eq : decode T k ans = value x) (unique : ((A ++ [x]).map value).Nodup)
    (ins : OwnerMatched.Inserted b r s u ans A.length m)
    (saved : TopCombine.Saved u t (slot s))
    (keep : (∀ z < A.length, ¬ equal s ans z) → JoinExtend.Kept s u)
    (pair : PairAt l r' x (s.getReg .x17) (s.getReg .x18))
    (vals : Loaded s x (s.getReg .x17) (s.getReg .x18)) :
    Linked t g.a m l r' value (A ++ [x]) := by
  obtain ⟨table,endEq,room⟩ := v.table h
  have startEq := JoinBand.base h v
  have prev := fun i hi => (prior.stored.prior startEq i hi).value
  have no (i : Nat) (hi : i < A.length) : ¬ equal s ans i := by
    intro hit
    apply Uniform2752.JoinWords.fresh unique i hi
    apply node_inj
    have e := prev i hi
    unfold JoinWrite.At at e
    rw [← eq,JoinWrite.encoded inner,e,hit.1,hit.2]
  have links := prior.links.push startEq endEq table (keep no) ins pair vals
  have := g.array.2
  refine ⟨prior.stored.use h v inner eq unique ins saved keep,
    links.move (JoinBand.use_band h v ins saved) (by omega) h.aligned.2 ?_⟩
  rw [List.length_append,List.length_singleton]
  omega

#print axioms Linked.use
end Alias29.U2752.JoinPick
