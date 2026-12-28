import Uniform2752JoinLinked

/-! One nonroot row from have through either the return to seek or
the full HASH and write. Both branches carry the suspended store. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinPackets (Body header)
open Uniform2752.JoinClean (Value pack scan)
open Uniform2752.JoinPartner (entry width)
open Uniform2752.JoinReuse (Pair)
open JoinRecover (Child)
open JoinContinue (Stored AtRow)
open JoinLoop (Updated fieldNat)
open TopSeek (loc Span startAt)
open TopBatch (w)
open OwnerMatched (Inserted request)
open LowerSeek (matchedIndex)
open Signer.Scan.RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

variable {l r : Child} {m a cap j d k : Nat} {out : List Pair}
  {s t : MachineState} {b : Word} {T : Tree}

def Exit (q : Hash) (b : Word) (s t : MachineState) (l r : Child) (m a cap d k : Nat)
    (value : Body → Value) (out : List Pair) (blocks : Nat) :=
  (blocks = 0 ∧ t.pc = b ∧ Updated s t (a+1) 0 ∧
    (∀ p, Stored t (test l r m) l.first.length r.first.length cap p out) ∧
    Linked t d k l r value (out.map (body l r))) ∨
  ∃ u i, blocks = 1 ∧ i < width l.first.length r.first.length a ∧
    Updated s u a ((startAt s .x8).toNat+32*(i+1)) ∧
    Inserted b (matchedIndex b) u t (q (request u)) out.length k ∧ JoinExtend.Kept u t ∧
    t.getReg .x26 = s.getReg .x26 ∧
    Stored t (test l r m) l.first.length r.first.length cap (startAt s .x8).toNat
      (out ++ [entry a i]) ∧
    Linked t d k l r value ((out ++ [entry a i]).map (body l r)) ∧
    (s.getReg .x7 = 0 → t.pc = loc b 18) ∧ (s.getReg .x7 = 1 → t.pc = b)

theorem Row.execute (h : Row s l r m a) (q : Hash) (f : Tree.Prepare)
    (site : LowerSeek.Site b) (pc : s.pc = loc b 24)
    (frame : Span (s.getReg .x4) 64) (partner : Span (s.getReg .x8) 64)
    (drawn : Span (s.getReg .x9) 64) (step : fieldNat s 0 = a) (fit : a+1 < 2^32)
    (st : AtRow s (test l r m) l.first.length r.first.length cap a out)
    (room : out.length < cap) (inner : j < leaves T.layer)
    (ready : Ready s out.length k d (w (header (T.producer j) (pack 0 0))) (T.producer j).tree)
    (left : Delivered s l ((a+2)/2)) (right : Delivered s r ((a+1)/2))
    (lo : Beyond s l.start) (hi : Beyond s r.start)
    (lower : Beyond s d) (al : d%8 = 0) (space : d+32*cap ≤ 2^24)
    (prior : Linked s d k l r ((scan T f).read (JoinWrite.table q) j) (out.map (body l r)))
    (clean : ((packets l r m cap).map ((scan T f).read (JoinWrite.table q) j)).Nodup) :
    ∃ t blocks, Run q s t blocks ∧
      Exit q b s t l r m a cap d k ((scan T f).read (JoinWrite.table q) j) out blocks := by
  obtain ⟨u,c,z,n,path,_,len,res⟩ := h.go site pc frame partner drawn step fit st room
  have size : d+32*(out.map (body l r)).length ≤ 2^24 := by rw [List.length_map];omega
  rcases res with ⟨next,write,saved⟩ | ⟨i,lt,next,write,pair,saved⟩
  · exact ⟨u,0,.steps path,.inl ⟨rfl,next,write,saved,prior.move write lower al size⟩⟩
  · have limit : z+i < width l.first.length r.first.length a := by omega
    have moved := prior.move write lower al size
    obtain ⟨t,run,ins,keep,same,done,linked,zero,one⟩ :=
      moved.put q f site next (ready.move write) inner
        (left.move write lo) (right.move write hi) limit pair saved clean
    have mode := write.regs .x7 (by decide)
    rw [mode] at zero one
    exact ⟨t,1,(Run.steps path).trans run,.inr ⟨u,z+i,rfl,limit,write,ins,keep,
      same.trans (write.regs .x26 (by decide)),done,linked,zero,one⟩⟩

#print axioms Row.execute
end
end Alias29.U2752.JoinPick
