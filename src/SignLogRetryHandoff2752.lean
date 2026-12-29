import SignLogRetryRoute2752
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

theorem extend_retry_frame (fr : Attached.Route.Frame SavedPath.region s t)
    (seed : ∀ q : Word, q = 16 ∨ q = 24 → t.getMem q = s.getMem q)
    (log : ∀ q : Word, 0x58200 ≤ q.toNat ∧ q.toNat ≤ 0x582d0 → t.getMem q = s.getMem q) :
    Attached.Route.Frame retryExtra s t := by
  intro q hq
  rcases hq with h | h | ((h | low) | ⟨i,hi,rfl⟩) | h
  · exact fr _ (.inl h)
  · exact fr _ (.inr (.inl h))
  · exact fr _ (.inr (.inr (.inl h)))
  · exact seed q low
  · apply log
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · exact fr _ (.inr (.inr (.inr h)))

theorem retry_top (out : HT3.Output r s t) : Attached.Route.Frame retryExtra s t := by
  apply extend_retry_frame (Attached.Route.Frame.top SavedPath.retained out)
  · intro q low
    rcases low with rfl|rfl <;> exact out.frame _ ⟨.inl (by decide),by decide⟩
  intro q band
  apply out.frame
  refine ⟨.inl (by omega),?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd band (by decide)

theorem retry_handoff (out : Handoff l r k pairs s t) :
    Attached.Route.Frame retryExtra s t := by
  apply extend_retry_frame (Attached.Route.Frame.handoff SavedPath.retained out)
  · intro q low
    have mark : 0x58000 ≤ markBase l := by cases l <;> decide
    rcases low with rfl|rfl
    · refine out.frame _ ⟨⟨.inl (by decide),?_⟩,by decide,
        .inl (by have : (16 : Word).toNat = 16 := rfl; omega)⟩
      cases l <;> decide
    · refine out.frame _ ⟨⟨.inl (by decide),?_⟩,by decide,
        .inl (by have : (24 : Word).toNat = 24 := rfl; omega)⟩
      cases l <;> decide
  intro q band
  have lo : 0x70000 ≤ markBase l := by cases l <;> decide
  apply out.frame
  refine ⟨⟨.inl (by omega),?_⟩,?_,.inl (by omega)⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl) <;> cases l <;> exact absurd band (by decide)
  · rintro rfl
    exact absurd band (by decide)

end Alias29.U2752.SignerLog.Scan
