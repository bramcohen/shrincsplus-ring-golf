import Uniform2754TransportBottomDriverRegion
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A D : Type} {n : ℕ}

variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) (d : Tape n)
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset

def active (state : Session sz × (K × Coord → Bool)) : Prop :=
  match state.1.1 with
  | .ask q _ => selectedRegion w q
  | _ => False

def screen (j : ℕ) := active w (walk w a u draw s pg (gate w) d j)

theorem debit_off (i : Fin n) (off : ¬screen w a u draw s pg d i.val) :
    debit w a u draw s pg (gate w) d i.val = 0 := by
  let e := (w.build a u).excluded
  let x := original (w.build a u)
  let c := action w a u draw s pg (gate w) d i.val
  have miss : ¬Action.live w e c x := by
    intro live
    change (w.firstOperand e (walk w a u draw s pg (gate w) d i.val).2
      (request (walk w a u draw s pg (gate w) d i.val).1)).isSome at live
    unfold screen at off
    generalize walk w a u draw s pg (gate w) d i.val = st at live off
    rcases st with ⟨⟨t,es⟩,r⟩
    cases t with
    | done | sign => exact silent w e r live
    | ask q _ => exact off (region w e r q live)
  exact if_neg miss

theorem screened (i : Fin n) (hit : strike w a u draw s pg (gate w) d i) :
    screen w a u draw s pg d i.val := by
  obtain ⟨q,h,_⟩ := hit
  unfold screen
  generalize walk w a u draw s pg (gate w) d i.val = st at h ⊢
  rcases st with ⟨⟨t,es⟩,r⟩
  cases t with
  | done | sign => contradiction
  | ask j k =>
    simp only [observation] at h
    split at h
    · rename_i e
      exact of_decide_eq_true e.2
    contradiction

def outputCap (j : ℕ) := flag (screen w a u draw s pg d j) * Menu.m

theorem screened_loss (i : Fin n) (surv : Tape n → ℚ) (nn : ∀ t, 0 ≤ surv t)
    (same : ∀ t z, surv (Function.update t i z) = surv t) :
    (fair n).ev (fun t => surv t * flag (strike w a u draw s pg (gate w) t i)) ≤
    (fair n).ev (fun t => surv t * outputCap w a u draw s pg t i.val) := by
  let masked := fun t : Tape n => surv t * flag (screen w a u draw s pg t i.val)
  have nn' (t) : 0 ≤ masked t := mul_nonneg (nn t) (by unfold flag; split <;> decide)
  have stable (t) (z) : masked (Function.update t i z) = masked t := by
    unfold masked screen
    rw [same,prefix_eq w a u draw s pg (gate w) t i z i.val le_rfl]
  have eq (t : Tape n) : surv t * flag (strike w a u draw s pg (gate w) t i) =
      masked t * flag (strike w a u draw s pg (gate w) t i) := by
    by_cases h : strike w a u draw s pg (gate w) t i
    · simp [masked,flag,h,screened w a u draw s pg t i h]
    simp [flag,h]
  rw [fair_ev,fair_ev]
  simp only [eq,outputCap,←mul_assoc]
  exact div_le_div_of_nonneg_right
    (active_loss i w a masked nn' stable _ (fun t => predict w a u draw s pg (gate w) t i))
    (Nat.cast_nonneg _)

#print axioms screened_loss
end
end Uniform2754.Compiler.Tape
