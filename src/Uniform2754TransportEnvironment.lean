import Uniform2754TransportConditioned
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550

def surroundings (T : Table) : Finset Table :=
  univ.filter (fun U => ∀ k, ¬LocalKey k → U k = T k)

theorem surroundings_mem (T U : Table) :
    U ∈ surroundings T ↔ ∀ k, ¬LocalKey k → U k = T k := by
  simp only [surroundings,mem_filter,mem_univ,true_and]

theorem around (T : Table) : MeasurableOn (fun k => ¬LocalKey k) (surroundings T) := by
  intro U V eq
  rw [surroundings_mem,surroundings_mem]
  exact ⟨fun h k hk => (eq k hk).symm.trans (h k hk),fun h k hk => (eq k hk).trans (h k hk)⟩

def Known {B : Type} (f : Table → B) : Prop :=
  ∀ U T, (∀ k, ¬LocalKey k → U k = T k) → f U = f T

variable {K A B : Type} [Fintype K] [DecidableEq K]
    (w : Layout K) (b : Table → Base) (e : Table → B)
    (d : B → Driver K A) (z : B → A) (fuel : B → ℕ)
    (choose : B → A → K → Half × Half) (T : Table) {out : Cursor K A}
    (g : w.Complete (b T) T (d (e T)) (z (e T)) (fuel (e T)) out (choose (e T)))
    (again : List K) (fs : List (Visit w))

set_option linter.constructorNameAsVariable false in
theorem environment_law (hb : Known b) (he : Known e) {x : K × Coord → Label}
    (hx : x ∈ box (w.build (w.menus (b T) T (d (e T)) g)
      (w.summary (b T) T (d (e T)) g again fs)).excluded) :
    let piece := w.historyPart (b T) T (d (e T)) g again fs x ∩ surroundings T
    let whole := w.historyEvent (b T) T (d (e T)) g again fs ∩ surroundings T
    ((piece.card : ℚ) / whole.card =
      ∏ j, mass (x j) / norm ((w.build (w.menus (b T) T (d (e T)) g)
        (w.summary (b T) T (d (e T)) g again fs)).excluded j)) ∧
    ∀ U ∈ piece, w.Complete (b U) U (d (e U)) (z (e U)) (fuel (e U)) out (choose (e U)) ∧
      (∀ f ∈ fs, f.Stable T U (b T)) ∧
      w.transcript (b U) U (out:=out) again fs = w.transcript (b T) T (out:=out) again fs := by
  intro piece whole
  have pos : (surroundings T).Nonempty := by
    refine ⟨T,?_⟩
    rw [surroundings_mem]
    exact fun _ _ => rfl
  refine ⟨w.conditional_count (b T) T (d (e T)) g again fs _ pos (around T) hx,?_⟩
  intro U hU
  unfold piece at hU
  rw [mem_inter,surroundings_mem] at hU
  have outside := hU.2
  rw [hb U T outside,he U T outside]
  apply (w.history_law (b T) T (d (e T)) g again fs (x:=x) hx).2 U
  unfold historyPart at hU
  rw [part,mem_filter] at hU ⊢
  exact hU.1

#print axioms environment_law
end
end Uniform2754.Menu.Transport.QueueSite.Layout
