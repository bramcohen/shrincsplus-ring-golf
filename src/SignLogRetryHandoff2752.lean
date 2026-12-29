import SignLogCapFrame2752
import SignMenuRouteFrame

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.Attached (Layer Handoff lower markBase)
open Alias29.U2752.Signer.Scan.Attached.Route (Keep Frame)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

variable {s t : MachineState} {r k : ℕ} {l : Layer} {pairs : Lower.Pairs}

theorem decode_pack {entry : MachineState} {h : Hash} {n b : ℕ} {a : BitVec 256}
    {p : Uniform2752.Digest.Place} (hit : AttachedEntry entry h s t n b a p)
    (x : Word) (pack : LogCap.PackWord x) : t.getMem x = s.getMem x := by
  have band := pack.bounds
  refine (hit.memory x ?_).trans ((reply_frame s a).mem x ?_)
  · refine ⟨by unfold Alias29.Images.Fields.Outside; omega,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd band (by decide)
  · refine ⟨?_,?_,.inr (by omega)⟩ <;> rintro rfl <;> exact absurd band (by decide)

theorem extend_retry_frame (fr : Attached.Route.Frame SavedPath.region s t)
    (pack : ∀ q, LogCap.PackWord q → t.getMem q = s.getMem q)
    (seed : ∀ q : Word, q = 16 ∨ q = 24 → t.getMem q = s.getMem q)
    (log : ∀ q : Word, 0x58200 ≤ q.toNat ∧ q.toNat ≤ 0x582d0 → t.getMem q = s.getMem q) :
    Attached.Route.Frame retryExtra s t := by
  intro q hq
  rcases hq with h | h | ((h | low | word) | ⟨i,hi,rfl⟩) | h
  · exact fr _ (.inl h)
  · exact fr _ (.inr (.inl h))
  · exact fr _ (.inr (.inr (.inl h)))
  · exact seed q low
  · exact pack q word
  · apply log
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · exact fr _ (.inr (.inr (.inr h)))

private theorem top_pack (out : HT3.Output r s t) (path : HT3.PathFrame s t)
    (x : Word) (word : LogCap.PackWord x) : t.getMem x = s.getMem x := by
  rcases word with (head|⟨i,rfl⟩)|root
  · apply out.frame
    simp only [Attached.Route.HeadTrail.pads,List.mem_cons,List.not_mem_nil,or_false] at head
    unfold HT3.Protected
    rcases head with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · exact PathWire.same_of_frame path i
  · apply out.frame
    simp only [LogCap.RootQuotientWord,List.mem_cons,List.not_mem_nil,or_false] at root
    unfold HT3.Protected
    rcases root with rfl|rfl|rfl|rfl <;> decide

private theorem lower_pack (out : Handoff l r k pairs s t) (path : PathWire.SamePads s t)
    (x : Word) (word : LogCap.PackWord x) : t.getMem x = s.getMem x := by
  rcases word with (head|⟨i,rfl⟩)|root
  · apply out.frame
    simp only [Attached.Route.HeadTrail.pads,List.mem_cons,List.not_mem_nil,or_false] at head
    refine ⟨⟨.inl ?_,?_⟩,?_,?_⟩
    · rcases head with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · cases l <;> rcases head with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · rintro rfl
      exact absurd head (by decide)
    · have band := Attached.mark_bounds l
      have range := LogCap.PadWord.bounds (x := x) (.inl (by
        simpa only [Attached.Route.HeadTrail.pads,List.mem_cons,List.not_mem_nil,or_false] using head))
      omega
  · exact path i
  · apply out.frame
    simp only [LogCap.RootQuotientWord,List.mem_cons,List.not_mem_nil,or_false] at root
    rcases root with rfl|rfl|rfl|rfl <;> cases l <;>
      exact ⟨⟨.inl (by decide),by decide⟩,by decide,.inl (by decide)⟩

theorem retry_top (out : HT3.Output r s t) (path : HT3.PathFrame s t) :
    Attached.Route.Frame retryExtra s t := by
  apply extend_retry_frame (Attached.Route.Frame.top SavedPath.retained out) (top_pack out path)
  · intro q low
    rcases low with rfl|rfl <;> exact out.frame _ ⟨.inl (by decide),by decide⟩
  intro q band
  apply out.frame
  refine ⟨.inl (by omega),?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd band (by decide)

theorem retry_handoff (out : Handoff l r k pairs s t) (path : PathWire.SamePads s t) :
    Attached.Route.Frame retryExtra s t := by
  apply extend_retry_frame (Attached.Route.Frame.handoff SavedPath.retained out) (lower_pack out path)
  · intro q low
    have mark : 0x58000 ≤ markBase l := by cases l <;> decide
    rcases low with rfl|rfl
    · refine out.frame _ ⟨⟨.inl (by decide),?_⟩,by decide,
        .inl (Nat.lt_of_lt_of_le (by decide) mark)⟩
      cases l <;> decide
    · refine out.frame _ ⟨⟨.inl (by decide),?_⟩,by decide,
        .inl (Nat.lt_of_lt_of_le (by decide) mark)⟩
      cases l <;> decide
  intro q band
  have lo : 0x70000 ≤ markBase l := by cases l <;> decide
  apply out.frame
  refine ⟨⟨.inl (by omega),?_⟩,?_,.inl (by omega)⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl) <;> cases l <;> exact absurd band (by decide)
  · rintro rfl
    exact absurd band (by decide)

#print axioms decode_pack
#print axioms retry_top
#print axioms retry_handoff
end Alias29.U2752.SignerLog.Scan
