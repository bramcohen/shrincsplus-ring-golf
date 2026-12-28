import Uniform2752JoinKept

/-! A first-pass list keeps the full values, labels, flags and child
links together. It can be used without completing the other child. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinPackets (Body header)
open Uniform2752.JoinClean (Value pack scan)
open Uniform2752.JoinPartner (entry width)
open Uniform2752.JoinReuse (Pair)
open JoinRecover (Child PairAt)
open JoinContinue (Stored)
open JoinLoop (Updated)
open TopHash (start slot)
open TopSeek (loc)
open TopBatch (w)
open OwnerMatched (Inserted request)
open LowerSeek (matchedIndex)
open Signer.Scan.RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 17000

structure Linked (s : MachineState) (d k : Nat) (l r : Child) (value : Body → Value)
    (A : List Body) : Prop where
  stored : JoinBand.Stored s d k value A
  links : Links s d l r A

variable {l r : Child} {m a cap p i j d k cur : Nat} {out : List Pair}
  {s t : MachineState} {b : Word} {T : Tree} {value : Body → Value} {A : List Body}

theorem empty : Linked s d k l r value [] :=
  ⟨fun _ h => by simp at h,fun _ h => by simp at h⟩

theorem Linked.move (h : Linked s d k l r value A) (u : Updated s t a cur)
    (lo : Beyond s d) (al : d%8 = 0) (room : d+32*A.length ≤ 2^24) :
    Linked t d k l r value A :=
  ⟨(band u lo).stored le_rfl al room h.stored,h.links.move (band u lo) le_rfl al room⟩

theorem Linked.put (q : Hash) (f : Tree.Prepare)
    (prior : Linked s d k l r ((scan T f).read (JoinWrite.table q) j) (out.map (body l r)))
    (site : LowerSeek.Site b) (pc : s.pc = loc b (matchedIndex b))
    (h : Ready s out.length k d (w (header (T.producer j) (pack 0 0))) (T.producer j).tree)
    (inner : j < leaves T.layer)
    (left : Delivered s l ((a+2)/2)) (right : Delivered s r ((a+1)/2))
    (limit : i < width l.first.length r.first.length a)
    (pair : PairAt l r (body l r (entry a i)) (s.getReg .x17) (s.getReg .x18))
    (st : Stored s (test l r m) l.first.length r.first.length cap p (out ++ [entry a i]))
    (clean : ((packets l r m cap).map ((scan T f).read (JoinWrite.table q) j)).Nodup) :
    ∃ t, Run q s t 1 ∧ Inserted b (matchedIndex b) s t (q (request s)) out.length k ∧
      JoinExtend.Kept s t ∧ t.getReg .x26 = s.getReg .x26 ∧
      Stored t (test l r m) l.first.length r.first.length cap p (out ++ [entry a i]) ∧
      Linked t d k l r ((scan T f).read (JoinWrite.table q) j)
        ((out ++ [entry a i]).map (body l r)) ∧
      (s.getReg .x7 = 0 → t.pc = loc b 18) ∧ (s.getReg .x7 = 1 → t.pc = b) := by
  obtain ⟨t,path,ins,keep,same,saved,values,mode⟩ :=
    JoinPick.put q f site pc h.ports h.ne inner h.header h.word left right limit pair st
      h.table h.base h.endEq prior.stored clean
  refine ⟨t,path,ins,keep,same,saved,⟨?_,?_⟩,mode⟩
  · rw [packet_prefix saved,List.length_append,List.length_singleton]
    exact values
  · rw [List.map_append,List.map_singleton]
    refine prior.links.push (b := b) (k := matchedIndex b) (ans := q (request s))
      (m := k) h.base ?_ ?_ keep ?_ pair (loaded left right limit pair)
    · rw [List.length_map];exact h.endEq
    · rw [List.length_map];exact h.table
    · rw [List.length_map];exact ins

#print axioms Linked.put
end
end Alias29.U2752.JoinPick
