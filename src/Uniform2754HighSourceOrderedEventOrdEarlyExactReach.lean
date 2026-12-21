import Uniform2754HighSourceOrderedEventOrdEarlyReach

/-! The residue enumeration cannot introduce a spurious branch.
This converse is needed when matching the ordered row lists. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {path : ℕ → Site} {bit b : ℕ → Bool} (hp : ∀ t, path (t+1) = step (path t) (bit t))
  (hb : ∀ i, 7 ≤ i → i ≤ 12 → bit i = b i)
local notation "Q" => fullRoots path bit
local notation "W" => window path bit

include hb in
theorem match_mark {t : ℕ} (hl : 8 ≤ t) (hu : t ≤ 13) (x : Site) :
    Skeleton.marked b t (pos path t x).val = true ↔ (t,x) ∈ W := by
  rw [mem_window,← marked_val]
  have he : Skeleton.root bit t = Skeleton.root b t := by
    rw [Skeleton.root,Skeleton.root,hb (t-1) (by omega) (by omega)]
  unfold Skeleton.marked
  rw [he]

include hp hb in
theorem exact_reach {n t : ℕ} (hl : 7 ≤ t) (hu : t+n ≤ 13) (x : Site) :
    Skeleton.paths b n (t+1) (pos path (t+1) x).val ≠ [] ↔ Shape.retained Q W n t x := by
  refine ⟨?_,fun h => List.ne_nil_of_mem (reach hp hb hl hu x h)⟩
  induction n generalizing t x with
  | zero => simp [Skeleton.paths]
  | succ n ih =>
    intro h
    rw [Skeleton.paths] at h
    split at h
    · exact False.elim (h rfl)
    rename_i hx
    dsimp only at h
    split at h
    case isFalse => exact False.elim (h rfl)
    rename_i hm
    rw [Shape.retained]
    refine ⟨?_,?_⟩
    · intro hc
      have he := (pos_root path bit hp (by omega) (by omega) x).mp hc
      rw [he,root_val,Skeleton.root,Nat.add_sub_cancel,hb t hl (by omega)] at hx
      exact hx (by simp [Skeleton.root])
    have hh (d : Bool)
        (hn : Skeleton.paths b n (t+1+1) (Skeleton.next b (t+1) (pos path (t+1) x).val d) ≠ []) :
        Shape.retained Q W n (t+1) (step x d) := by
      have hpos : 0 < n := by cases n <;> simp [Skeleton.paths] at hn ⊢
      apply ih (by omega) (by omega)
      rw [pos_step path bit hp,next_val]
      simp only [Skeleton.next,hb (t+1) (by omega) (by omega)] at hn ⊢
      exact hn
    simp only [Bool.or_eq_true] at hm
    rcases hm with (hm|hm)|hm
    · exact Or.inl ((match_mark hb (by omega) (by omega) _).mp hm)
    · exact Or.inr (Or.inl (hh false (by simpa using hm)))
    exact Or.inr (Or.inr (hh true (by simpa using hm)))

#print axioms exact_reach
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
