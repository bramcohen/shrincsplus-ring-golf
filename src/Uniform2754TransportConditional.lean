import Uniform2754TransportObserved
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550
variable {K S : Type} [Fintype K] [DecidableEq K]
variable (w : Layout K) (a : K → Accepted) (u : Setup K S)

def part (x : K × Coord → Label) : Finset Table :=
  univ.filter (w.observes a u x)
def event : Finset Table := (box (w.build a u).excluded).biUnion (w.part a u)

set_option linter.constructorNameAsVariable false in
theorem observed_law
    (base : ∀ x y, u.base x = u.base y)
    (valid : ∀ r ∈ w.requests a u (original (w.build a u)), w.legitimate a r)
    (askedAll : ∀ p, examined a p → w.read p ∈ w.requests a u (original (w.build a u)))
    (T : Table) (ht : w.FromTable a u T)
    (record : ∀ r ∈ w.domain a u, output (w.hidden a) r (w.answer a u T r) =
      output (w.hidden a) r (u.fixed r))
    {x : K × Coord → Label} (hx : x ∈ box (w.build a u).excluded) :
    Slice.prob (w.part a u x) / Slice.prob (w.event a u) =
      ∏ j, mass (x j) / norm ((w.build a u).excluded j) := by
  have covers := w.covered a u valid askedAll
  have eq (y) (hy : y ∈ box (w.build a u).excluded) :
      w.part a u y = Slice.group (w.refined a u covers) y := by
    ext t
    simp only [w.group_iff a u covers hy t,part,mem_filter,mem_univ,true_and]
  have union : w.event a u =
      (box (w.build a u).excluded).biUnion (Slice.group (w.refined a u covers)) :=
    Finset.biUnion_congr rfl eq
  have hp : 0 < Slice.prob (w.event a u) := by
    have witness : T ∈ w.event a u := by
      rw [event,mem_biUnion]
      refine ⟨original (w.build a u),admitted _,?_⟩
      simp only [part,mem_filter,mem_univ,true_and]
      exact ⟨w.actual_mark a u T ht,record⟩
    exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨T,witness⟩)) (Nat.cast_pos.mpr Fintype.card_pos)
  rw [union] at hp ⊢
  rw [eq x hx]
  exact w.refined_law a u base covers hx hp

#print axioms observed_law
end
end Uniform2754.Menu.Transport.QueueSite.Layout
-- probe orig032 1231
