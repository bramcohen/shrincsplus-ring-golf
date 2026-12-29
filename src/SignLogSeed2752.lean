import SignLogResumeHigh2752
import SignLogCompareReport2752

/-! See docs/reduction/SignLogSeed2752.md. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route (Request Following)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
set_option autoImplicit false
set_option maxRecDepth 16000

def Seeded (entry s : MachineState) : Prop :=
  ∀ q : Word, q = 16 ∨ q = 24 → s.getMem q = entry.getMem q

variable {entry tree old decoded s t : MachineState} {h : Hash} {mark : Mark}
    {st : St} {n k target : ℕ} {p : Place} {l : Layer}

theorem Seeded.key (a : Seeded entry s) (b : Seeded entry t) :
    s.getMem 24 ++ s.getMem 16 = t.getMem 24 ++ t.getMem 16 := by
  rw [a 24 (.inr rfl),a 16 (.inl rfl),b 24 (.inr rfl),b 16 (.inl rfl)]

theorem live_seed (live : Live' entry h mark (retryMemory entry h tree) n k st s) :
    Seeded entry s := by
  intro q hq
  have out : Outside q := by rcases hq with rfl|rfl <;> unfold Outside <;> decide
  exact live.1.tables.2.2.2 ⟨q,out⟩ hq

theorem request_seed (req : Request retryExtra old decoded p n k l s)
    (a : Seeded entry old) : Seeded entry s :=
  fun q hq => (req.extra q (.inl (.inr hq))).trans (a q hq)

theorem following_seed (next : Following retryExtra old decoded p n k l s)
    (a : Seeded entry old) : Seeded entry s := by
  cases l <;> simp only [Following] at next <;>
    exact fun q hq => (next.extra q (.inl (.inr hq))).trans (a q hq)

theorem after_seed (after : TargetStages.Retry.After h old decoded p n k l target s)
    (a : Seeded entry old) : Seeded entry s := by
  obtain ⟨_,t,_,frame,next,_⟩ := after
  intro q hq
  exact (frame.route q (.inr (.inr (.inl (.inr hq))))).symm.trans
    (following_seed next a q hq)

end Alias29.U2752.SignerLog.Scan
