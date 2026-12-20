import Uniform2754LatePrefixRepresent

/-! A common charge for all representatives of a fixed choice.
Summing these charges uses the enumerated transition budget. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

variable {l r : List (Fin n)}

def chargeChoice (k : Fin 3) (t : ℕ) (u : Frame n j) (μ : Fin n → ℕ)
    (l : List (Fin n)) (w : Sample n j) (f : State → ℚ) (a : Choice n) :=
  probability u.P * (u.factor * (probability (history u.H) *
    (1/2)^(active k w.x w.y w.tr t).card *
    Choice.cost (previous w.x t) (rowFor k n j) t (resetAt k t u)
      (observed k w.x w.y w.tr t) μ l rankPrice f a))

theorem chargeChoice_nn (pos : 0 ≤ u.factor) (k : Fin 3) (t : ℕ) (μ : Fin n → ℕ)
    (l : List (Fin n)) (w : Sample n j) (f : State → ℚ) (nn : ∀ s, 0 ≤ f s) (a : Choice n) :
    0 ≤ chargeChoice k t u μ l w f a := by
  apply mul_nonneg (probNN _)
  apply mul_nonneg pos
  apply mul_nonneg (mul_nonneg (probNN _) (by positivity))
  exact mul_nonneg (draw_weight _ _ _ _) (plan_nn _ _ _ _ _ _ _
    (fun v => resume_nn _ _ _ _ _ _ v nn) _)

theorem charge_sum (z : Stable k q t u μ p D) (hw : w.hit q t u)
    (pos : 0 ≤ u.factor) (hi : t < 46)
    (ids : Tracks (active k w.x w.y w.tr t) μ u.state.marks l r)
    (f : State → ℚ) (nn : ∀ s, 0 ≤ f s) :
    ((offered k t u w).map (chargeChoice k t u μ l w f)).sum ≤
      Frame.allowance u (step rankPrice (rowFor k n j) t f) := by
  have facts := z.localFacts w hw
  have sub : l.toFinset ⊆ active k w.x w.y w.tr t :=
    fun i m => ids.inside i (List.mem_toFinset.mp m)
  have marks : (resetAt k t u).marks.active = l.map μ := by
    unfold resetAt State.reset; split <;> exact ids.left
  have center : (resetAt k t u).center = (active k w.x w.y w.tr t).card := by
    unfold resetAt State.reset; split <;> exact facts.core.center
  have bound := choices_bound facts.core.counts.reset (previous w.x t) rankPrice f nn u.state
    rfl u.H _ hi (fun i _ => z.lanes i) l ids.distinct sub μ marks center
  have total := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound pos) (probNN u.P)
  rw [mul_list_sum,mul_list_sum,mul_list_sum,List.map_map,List.map_map,List.map_map] at total
  refine le_trans total (le_of_eq ?_)
  unfold Frame.allowance weight
  ring

#print axioms charge_sum
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
