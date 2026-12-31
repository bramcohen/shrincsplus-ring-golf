import SignLogRowDraw2752
import SignLogRowLimits2752

namespace Uniform2752.GiveUp.LogRows
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
open Alias29.U2752.OfferClass (packet)
open DirectRows (strictHit matchOffer)
open Uniform2752.CountScreen (newCT)
open Uniform2752.Reuse.Mask (FirstPass)
open ShrincsGolfCandidate.Match (pr)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

variable {D : Finset Query} {i : Fin 4} {p : Digest.Place} {b c : ℕ}

theorem Header.answer (h : Header D i p b c) (s : MachineState) (n : ℕ)
    (u : D → Ans) (tape : Fin (2^25) → Ans) (v : R D i.val p → Ans) :
    (fun j => Refresh.prefixHash s n ((place (R D i.val p)).install u v,tape)
      (packet i.val b c (payload j))) =
    (fun j => BitVec.ofFin (((drawSplit h.draw).equiv v).2 j)) := by
  funext j
  rw [h.read s n u v tape,draw_read,Header.site,Equiv.symm_apply_apply]

def Header.fromExecution (h : Header D i p b c) (s : MachineState) (n : ℕ)
    (u : D → Ans) (tape : Fin (2^25) → Ans)
    (B : (D → Ans) → Prop) (carry : Fin (newCT i.val))
    (short : ((drawSplit h.draw).N → Ans) → Prop)
    (order : ((drawSplit h.draw).N → Ans) → List (Fin (2^256)))
    (size : ∀ z, ¬ short z → (order z).length = offers i.val)
    (unique : ∀ z, ¬ short z → (order z).Nodup)
    (small : pr short ≤ (Uniform2753.CountScreen.Rates.loss i.val : ℝ))
    (simulation : ∀ v : R D i.val p → Ans, ¬ short (((drawSplit h.draw).equiv v).1) →
      B ((place (R D i.val p)).install u v) →
      lost (strictHit carry) (matchOffer carry)
        (fun j => Refresh.prefixHash s n ((place (R D i.val p)).install u v,tape)
          (packet i.val b c (payload j))) (order (((drawSplit h.draw).equiv v).1)) 14 = true) :
    FirstPass i.val (R D i.val p) (fun v => B ((place (R D i.val p)).install u v)) :=
  fromSearch (drawSplit h.draw) _ i carry short order size unique small fun v ok fail => by
    have e := simulation v ok fail
    rw [h.answer s n u tape v] at e
    exact e

end
end Uniform2752.GiveUp.LogRows
