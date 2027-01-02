import SignLogOwnerCallSites2752
import SignLogCapAppend2752

/-! An indexed attempt pays even for the slot rejected by the helper.
The size bound is a consequence on the successful path. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads (appendSite)
open Alias29.U2752.LogHeads.Append (Chain Accept Outcome loaded parent bucket indexed entrySite)
open SignerLog (image)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {h : Height} {s t : MachineState} {xs : List Word} {d : Word}

structure Attempt (h : Height) (s t : MachineState) (d : Word) (xs : List Word) : Prop where
  regs : RegsPreserved [.x1,.x9,.x16,.x17,.x18,.x19] s t
  result : Outcome (Alias29.U2752.LogHeads.Append.loaded (appending h s)) t d xs 256
  exit :
    (Accept s xs 256 ∧ (xs ++ [s.getReg .x8]).length ≤ 256 ∧ t.pc = h.seek+576 ∧
      t.mem = (s.setWord32 d ((s.getReg .x8).truncate 32)).mem) ∨
    (¬ Accept s xs 256 ∧ t.pc = h.miss ∧ t.mem = s.mem)

theorem attempt (pc : s.pc = h.seek+528)
    (span : TopSeek.Span (s.getReg .x4) 64) (near : parent s = s.getReg .x6)
    (chain : Chain s (bucket s) xs d) :
    ∃ t k, Steps SignerLog.image s k k t ∧ k ≤ 2568 ∧ Attempt h s t d xs := by
  obtain ⟨u,n,run,limit,out⟩ := indexed (s := appending h s) entrySite appendSite rfl
    (span.load 20 (by decide) (by decide)) (span.load 8 (by decide) (by decide))
    near (chain.keep rfl)
  refine ⟨u,1+n,(call_append pc).trans run,by omega,?_,out,?_⟩
  · intro r hr
    have clean : r ∉ LogHeads.Append.clobber := by
      cases r <;> first | exact absurd hr (by decide) | decide
    have keep := out.regs r clean
    cases r <;> first | exact absurd hr (by decide) | exact keep
  · by_cases ok : Accept s xs 256
    · refine .inl ⟨ok,?_,(append_return out).1 ok,(out.saved ok).2⟩
      rw [List.length_append,List.length_singleton]
      exact ok.1
    · exact .inr ⟨ok,(append_return out).2 ok,(out.miss ok).2⟩

#print axioms attempt
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
