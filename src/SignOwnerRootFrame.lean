import SignRunFrame
import SignOwnerRootCaller
import SignVisitRoute

/-! Lift the internal batch's 32-bit frame to full memory equality on
the live visit's protected region. No alignment premise is required on
the keys of the projection. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open RingRows (Run OutsideMemory)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {s t : MachineState} {h : Tree} {g : HT3.Loop.Layout} {q : Hash}
  {ys : TopBatch.Items} {p m r blocks cycles : Nat}

/-- The general memory frame at the parent's combine entry. -/
theorem Last.memory (witness : Last h g p m r s)
    (out : OwnerLoop.Batch q h.seek 90 g p m s t ys blocks cycles)
    (x : Word) (keep : x.toNat < 0x2000 ∨ (0x2060 ≤ x.toNat ∧ x.toNat < 0x101000) ∨
      g.d+4*g.cap ≤ x.toNat) : t.getMem x = s.getMem x := by
  by_cases bad : OutsideMemory x
  · obtain ⟨u,_,pre,trace,_⟩ := out.trace
    have steps : Run q s u 0 := .steps pre
    have suffix := trace.run.replay (R := Run q) Run.steps Run.hash Run.trans
    exact (steps.trans suffix).outside bad
  unfold OutsideMemory at bad
  have eq := witness.aligned out x.toNat (by omega) (by omega) keep
  rw [TopBatch.w,BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  exact eq

/-- Keep the retry records, visited bitmaps, path data, count tables,
scan counters, decoded fields and immutable payload. -/
theorem Last.frame (witness : Last h g p m r s)
    (out : OwnerLoop.Batch q h.seek 90 g p m s t ys blocks cycles)
    (fits : g.d+4*g.cap ≤ 0xff6000) : Attached.Route.Frame VisitData.region s t := by
  intro x hx
  apply witness.memory out
  rcases hx with (small|high)|bitmap|((heap|cell)|payload)|counter|fields
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact .inl (by decide)
  · omega
  · unfold Bitmap.Region at bitmap; omega
  · unfold SavedPath.region at heap; omega
  · have := cell.bounds; omega
  · unfold Menu.payloadWords at payload; omega
  · simp only [Attached.Route.Counter,List.mem_cons,List.not_mem_nil,or_false] at counter
    rcases counter with rfl|rfl|rfl|rfl|rfl <;> exact .inl (by decide)
  · rcases fields with low|low|rfl
    · omega
    · omega
    · exact .inl (by decide)

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
