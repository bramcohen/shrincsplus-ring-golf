import Uniform2752JoinArrive

/-! Issue the selected internal request in either lower prefix mode.
Keeping the intermediate scan gives a frame for every previous cell. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinClean (Value scan pack decode node_inj)
open Uniform2752.JoinPackets (Body header)
open JoinBand (Stored)
open TopHash (PairReady start slot pairState)
open TopBatch (w)
open HT3.Matched (Table old equal)
open OwnerMatched (Site request origin Inserted)
open TopSeek (loc)
open Signer.Scan.RingRows (Run)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {s t : MachineState} {b : Word} {i n m a j : Nat}
  {T : Tree} {x : Body} {A : List Body}

theorem issue (q : Hash) (site : Site b i) (pc : s.pc = loc b i)
    (pair : PairReady s) (h : Table s n m)
    (clear : ∀ z < n, ¬ equal s (q (request s)) z) :
    ∃ t, Run q s t 1 ∧ Inserted b i s t (q (request s)) n m ∧ JoinExtend.Kept s t := by
  let y := pairState s (origin b i)
  have call := pair.call_shared site.pair (pc.trans OwnerMatched.at_entry.symm)
  have asked : Run q y (writeHash y (q (request s))) 1 := by
    have eq : hashInput y = request s := call.input
    rw [← eq]
    exact .hash call.op call.ports.mode call.valid (by rw [eq];rfl)
  obtain ⟨u,run,next,f,r⟩ := OwnerMatched.reply site pc pair h (q (request s))
  obtain ⟨t,k,steps,_,finish⟩ := OwnerMatched.scan site next f.layout
  exact ⟨t,(Run.steps call.prep).trans (asked.trans (.steps (run.trans steps))),
    OwnerMatched.insert h f r finish,JoinExtend.preserve h f finish clear⟩

theorem Loaded.answer (h : Loaded s x (s.getReg .x17) (s.getReg .x18))
    (head : TopHash.header s = w (header (T.producer j) (pack 0 0)))
    (tree : s.getMem 0x2008 = (T.producer j).tree) (q : Hash) (f : Tree.Prepare) :
    decode T j (q (request s)) = (scan T f).read (JoinWrite.table q) j x := by
  obtain ⟨_,_,u,v,rfl,left,right⟩ := h
  exact Uniform2752.JoinWords.decoded T f (fun z => q z) j u v _
    (JoinWrite.packet_eq head tree left right)

theorem append (q : Hash) (f : Tree.Prepare) (site : Site b i) (pc : s.pc = loc b i)
    (ports : TopHash.Ports s) (ne : s.getReg .x4 ≠ s.getReg .x6)
    (inner : j < leaves T.layer) (head : TopHash.header s = w (header (T.producer j) (pack 0 0)))
    (tree : s.getMem 0x2008 = (T.producer j).tree)
    (h : Loaded s x (s.getReg .x17) (s.getReg .x18))
    (table : Table s A.length m) (base : start s = w a)
    (endEq : slot s = w (a+32*A.length))
    (prior : Stored s a m ((scan T f).read (JoinWrite.table q) j) A)
    (unique : ((A ++ [x]).map ((scan T f).read (JoinWrite.table q) j)).Nodup) :
    ∃ t, Run q s t 1 ∧ Inserted b i s t (q (request s)) A.length m ∧
      JoinExtend.Kept s t ∧ Stored t a m ((scan T f).read (JoinWrite.table q) j) (A ++ [x]) ∧
      t.getReg .x26 = s.getReg .x26 := by
  have eq := h.answer head tree q f
  have no (z : Nat) (hz : z < A.length) : ¬ equal s (q (request s)) z := by
    intro hit
    apply Uniform2752.JoinWords.fresh unique z hz
    apply node_inj
    have e := (prior.prior base z hz).value
    unfold JoinWrite.At at e
    rw [← eq,JoinWrite.encoded inner,e,hit.1,hit.2]
  have pair : PairReady s := ⟨ports,ne,table.space.nodeFrame,h.1,h.2.1⟩
  obtain ⟨t,path,ins,keep⟩ := issue q site pc pair table no
  exact ⟨t,path,ins,keep,prior.write base endEq table inner eq unique ins (fun _ => keep)⟩

#print axioms append
end Alias29.U2752.JoinPick
