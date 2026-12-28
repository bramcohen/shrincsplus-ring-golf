import Uniform2752JoinAfter

/-! A hit in the lazy pass, or while completing that pass, consumes
one HASH block. The new stored list is the next logical prefix. -/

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
open TopHash (start slot)
open TopSeek (loc)
open TopBatch (w)
open OwnerMatched (Inserted request)
open LowerSeek (matchedIndex)
open Signer.Scan.RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

variable {l r : Child} {m a cap p i j d k : Nat} {out : List Pair}
  {s : MachineState} {b : Word} {T : Tree}

theorem unique {value : Body → Value}
    (clean : ((packets l r m cap).map value).Nodup)
    (st : Stored s (test l r m) l.first.length r.first.length cap p out) :
    ((out.map (body l r)).map value).Nodup := by
  rw [packet_prefix st]
  exact clean.sublist ((List.take_sublist _ _).map _)

theorem put (q : Hash) (f : Tree.Prepare)
    (site : LowerSeek.Site b) (pc : s.pc = loc b (matchedIndex b))
    (ports : TopHash.Ports s) (ne : s.getReg .x4 ≠ s.getReg .x6)
    (inner : j < leaves T.layer) (head : TopHash.header s = w (header (T.producer j) (pack 0 0)))
    (tree : s.getMem 0x2008 = (T.producer j).tree)
    (left : Delivered s l ((a+2)/2)) (right : Delivered s r ((a+1)/2))
    (limit : i < width l.first.length r.first.length a)
    (pair : PairAt l r (body l r (entry a i)) (s.getReg .x17) (s.getReg .x18))
    (st : Stored s (test l r m) l.first.length r.first.length cap p (out ++ [entry a i]))
    (table : HT3.Matched.Table s out.length k) (base : start s = w d)
    (endEq : slot s = w (d+32*out.length))
    (prior : JoinBand.Stored s d k ((scan T f).read (JoinWrite.table q) j) (out.map (body l r)))
    (clean : ((packets l r m cap).map ((scan T f).read (JoinWrite.table q) j)).Nodup) :
    ∃ t, Run q s t 1 ∧ Inserted b (matchedIndex b) s t (q (request s)) out.length k ∧
      JoinExtend.Kept s t ∧ t.getReg .x26 = s.getReg .x26 ∧
      Stored t (test l r m) l.first.length r.first.length cap p (out ++ [entry a i]) ∧
      JoinBand.Stored t d k ((scan T f).read (JoinWrite.table q) j)
        ((packets l r m cap).take (out.length+1)) ∧
      (s.getReg .x7 = 0 → t.pc = loc b 18) ∧ (s.getReg .x7 = 1 → t.pc = b) := by
  have ok := unique clean st
  rw [List.map_append (f := body l r),List.map_singleton] at ok
  have step := append (a := d) (m := k) (A := out.map (body l r)) q f (.lower site)
    pc ports ne inner head tree (loaded left right limit pair)
  rw [List.length_map] at step
  obtain ⟨t,path,ins,keep,values,same⟩ := step table base endEq prior ok
  obtain ⟨saved,zero,one⟩ := after table ins keep st
  have e := packet_prefix saved
  rw [List.map_append,List.map_singleton,List.length_append,List.length_singleton] at e
  rw [e] at values
  exact ⟨t,path,ins,keep,same,saved,values,zero,one⟩

#print axioms put
end
end Alias29.U2752.JoinPick
