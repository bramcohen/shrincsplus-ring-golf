import Uniform2754LatePrefixPinPrice
import Uniform2754LatePrefixPendingCost

/-! Factor out the product of the old fees for exactly the lanes
awakened by the new action. -/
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

theorem new_price (z : Stable k q t u μ p D) (hw : w.hit q t u)
    (h : Legal k w.x w.y w.tr) (hj : j < 44) (le : t ≤ j) :
    let A := busy k w.x w.y w.tr t
    let N := newUses w.tr t
    let r := rowFor k n j
    let d := observed k w.x w.y w.tr t
    let raw := (selection k w.x w.y w.tr t).raw r t d
    probability (history (w.cut k t u.H)) ≤ probability (history u.H) *
      ((1/2)^A.card * ((∏ i ∈ N, (owed k w.x w.y w.tr t D i : ℚ)) * raw)) := by
  let N := newUses w.tr t
  let f := owed k w.x w.y w.tr t D
  let raw := (selection k w.x w.y w.tr t).raw (rowFor k n j) t (observed k w.x w.y w.tr t)
  suffices ∃ g : Fin n → ℚ, (∏ i ∈ N, g i) = raw ∧
      ∀ i ∈ N, probability (w.cut k t u.H i) ≤ probability (u.H i) * (f i * g i) by
    obtain ⟨g,prod,paid⟩ := this
    have bound := cut_probability z hw h (by omega) (fun i => (f i : ℚ) * g i) paid
    rw [prod_mul_distrib,prod] at bound
    exact bound
  have facts := z.localFacts w hw
  unfold N
  cases e : atTime w.tr t with
  | none =>
    rw [uses_idle e]
    exact ⟨fun _ => 1,by simp [raw,selection,e,Plan.raw],by simp⟩
  | some a =>
    have lt : t < j := by by_contra no; simp [atTime,no] at e
    cases a with
    | inl uv =>
      obtain ⟨i,v⟩ := uv
      rw [uses_single e]
      refine ⟨fun _ => raw,prod_singleton _ _,?_⟩
      intro l m
      obtain rfl := mem_singleton.mp m
      exact single_pin_price facts h hj lt e
    | inr l =>
      let c := Event.turn w.x t
      have pick : w.tr ⟨t,lt⟩ = some (.inr l) := by simpa [atTime,lt] using e
      have ne : l c ≠ l (!c) := fun eq => (by cases c <;> decide : c ≠ !c)
        (pair_injective h ⟨t,lt⟩ l pick eq)
      have uses : newUses w.tr t = insert (l c) {l (!c)} := by
        rw [(uses_pair e).1,←(uses_pair e).2]
        exact waiting_set (due_iff.mpr ⟨⟨t,lt⟩,rfl,pick⟩) c
      let g (i : Fin n) := laneRate k w t (t+1)
        (if i = l c then GoalSite.alternate else GoalSite.outer) i
      rw [uses]
      refine ⟨g,?_,?_⟩
      · rw [prod_insert (by simpa using ne),prod_singleton]
        simp only [g,if_pos rfl,if_neg ne.symm,raw,selection,e,Plan.raw]
        rfl
      · intro i hi
        rcases mem_insert.mp hi with rfl|m
        · have pay := pair_pin_price facts h hj lt e c
          simpa only [f,g,c,if_true] using pay
        · obtain rfl := mem_singleton.mp m
          have pay := pair_pin_price facts h hj lt e (!c)
          have diff : (!c) ≠ Event.turn w.x t := by unfold c; cases Event.turn w.x t <;> decide
          simpa only [f,g,if_neg ne.symm,if_neg diff] using pay

#print axioms new_price
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
