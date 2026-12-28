import Uniform2752JoinIssue
import Uniform2752JoinTwinScan

/-! Internal insertion without uniqueness. Old low words are stable,
and the full frame is stable outside the active list. -/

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

structure AnyInsert (s t : MachineState) : Prop where
  low : ∀ z : Word, z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat →
    (z.toNat < (slot s).toNat ∨ (slot s).toNat+32 ≤ z.toNat) →
    extractWord32 (t.getMem z) 0 = extractWord32 (s.getMem z) 0
  keep : ∀ z : Word, z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat → z ≠ s.getReg .x4 →
    (z.toNat < (start s).toNat ∨ (slot s).toNat+32 ≤ z.toNat) → t.getMem z = s.getMem z
  marked : s.getReg .x26 ≠ 0 → t.getReg .x26 ≠ 0
  clean : t.getReg .x26 = 0 → s.getReg .x26 = 0 ∧ JoinExtend.Kept s t

theorem issue_any (q : Hash) (site : Site b i) (pc : s.pc = loc b i)
    (pair : PairReady s) (h : Table s n m) :
    ∃ t, Run q s t 1 ∧ Inserted b i s t (q (request s)) n m ∧ AnyInsert s t := by
  let y := pairState s (origin b i)
  have call := pair.call_shared site.pair (pc.trans OwnerMatched.at_entry.symm)
  have asked : Run q y (writeHash y (q (request s))) 1 := by
    have eq : hashInput y = request s := call.input
    rw [← eq]
    exact .hash call.op call.ports.mode call.valid (by rw [eq];rfl)
  obtain ⟨u,run,next,f,r⟩ := OwnerMatched.reply site pc pair h (q (request s))
  obtain ⟨t,k,steps,_,finish⟩ := OwnerMatched.scan site next f.layout
  have ins := OwnerMatched.insert h f r finish
  obtain ⟨v,parsed,pos,entry⟩ := f.saved
  have count := h.count
  refine ⟨t,(Run.steps call.prep).trans (asked.trans (.steps (run.trans steps))),ins,
    ?_,?_,?_,?_⟩
  · intro z away gap
    rw [finish.low,entry.mem _ (by rw [pos];exact gap),parsed.mem _ away]
  · intro z away ne gap
    rw [finish.outside f.layout z (by rwa [f.frame]) (by rwa [f.cursor,f.record]),
      entry.mem _ (by rw [pos];omega),parsed.mem _ away]
  · intro bad
    rcases ins.twins with ⟨_,same,_⟩ | ⟨_,_,_,_,one,_⟩
    · rw [same];exact bad
    · rw [one];decide
  · intro zero
    rcases ins.twins with ⟨clear,same,_⟩ | ⟨_,_,_,_,one,_⟩
    · exact ⟨same.symm.trans zero,JoinExtend.preserve h f finish clear⟩
    · rw [one] at zero
      contradiction

#print axioms issue_any
end Alias29.U2752.JoinPick
