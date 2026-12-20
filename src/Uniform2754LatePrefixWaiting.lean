import Uniform2754LatePrefixMarkAge
import Uniform2754LatePrefixSurvive

/-! A pending observation is charged at its own date. The two new
waiting lanes carry no old marks into that date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n}
variable {μ : Fin n → ℕ} {H : Finset (Fin n)}

theorem Legal.wait_off (h : Legal k x y tr) (hw : i ∈ waiting tr (t+1)) :
    i ∉ touched k x y tr t := by
  have off := h.inactive (mem_union.mpr (.inr hw) : i ∈ newUses tr t)
  intro mem
  have single := (mem_union.mp mem).resolve_left off
  obtain ⟨p,z,pair,_⟩ := waiting_iff.mp hw
  obtain ⟨v,e⟩ := singles_iff.mp single
  rw [pair] at e
  cases e

theorem Legal.wait_clear (h : Legal k x y tr) (r : Row)
    (clear : ∀ i ∈ newUses tr t, μ i = 0)
    (hw : i ∈ waiting tr (t+1)) :
    advanceMask r t ((calendar k x y tr).helpers t) μ i = 0 := by
  have off : i ∉ (calendar k x y tr).helpers t :=
    fun e => h.wait_off hw (test_observed e)
  have z := clear i (mem_union.mpr (.inr hw))
  unfold advanceMask
  split
  · rfl
  · simp [groupMask,off,z]

theorem Legal.wait_unmarked (h : Legal k x y tr) (hw : i ∈ waiting tr t) :
    i ∉ (calendar k x y tr).helpers t := by
  intro mem
  simp only [calendar] at mem
  split at mem
  · exact disjoint_left.mp (busy_disjoint h t) mem hw
  · have send := (mem_filter.mp mem).2
    have use : i ∈ newUses tr t :=
      mem_union.mpr (.inl (singles_iff.mpr ⟨false,send⟩))
    exact h.inactive use (mem_union.mpr (.inr hw))

theorem RankAction.pendingJoins {K L : Finset (Fin n)} {d : Check} {count : ℕ}
    (h : Legal k x y tr) (clear : ∀ i ∈ waiting tr t, μ i = 0)
    (act : RankAction μ K count d ((calendar k x y tr).helpers t) L) :
    RankAction μ K count d ((calendar k x y tr).helpers t)
      (L ∪ joins k x y t (waiting tr t)) := by
  suffices ∀ S ⊆ waiting tr t, RankAction μ K count d ((calendar k x y tr).helpers t) (L ∪ S) from
    this _ (filter_subset _ _)
  intro S
  induction S using Finset.induction_on with
  | empty => simp [act]
  | @insert i S no ih =>
    intro sub
    obtain ⟨mem,s⟩ := insert_subset_iff.mp sub
    rw [union_insert]
    exact (ih s).grow i (clear i mem) (h.wait_unmarked mem)

#print axioms RankAction.pendingJoins
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
