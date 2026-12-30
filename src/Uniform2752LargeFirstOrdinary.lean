import Uniform2752LargeFirstGridWeight
import Uniform2752InteriorBandActual

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Donor Contacts.Sieve Contacts.Sieve.Columns.Fanout
open Uniform2752InteriorBandTariff
variable {q : ℕ}

def retainedPool (s : ℕ) := univ.filter (retainedCell s)

def atCell (p : Tapes (Fin q)) (w : Path) (s : ℕ) (k : Key) :=
  occupied p (s+2+k.1.val) (markerSite w s k.1.val k.2.val)

private theorem member_of_subset_filter {X : Type} {s : Finset (Finset X)} {A U : Finset X}
    (h : A ∈ s.filter (fun x => x ⊆ U)) : A ∈ s ∧ A ⊆ U :=
  mem_filter.mp h

/-- At a slot after the first, transfer the actual occupied cells
to the antichain polynomial used by the first-slot schedule. -/
theorem ordinary_cover {p : Tapes (Fin q)} {w : Path} {j s z u d : ℕ}
    (early : s < 36) (after : j < s) (need : request p w j s)
    (center : ∀ l, p.pos l s = w.site s → p.dir l s = w.dir s)
    (noD : ¬ occupied p s (siteD w s))
    (noO : ¬ occupied p (s+1) (siteO w s))
    (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (K : Consts) (hu : 0 < K.weight)
    (check : Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true) :
    let T := polynomial K q ((Wave.coverage q z u d).getD s 0)
    1 ≤ ∑ A ∈ (Later.family id (retainedPool s) T).filter (fun A => ∀ k ∈ A, atCell p w s k),
      Later.coeff K.weight T (Later.shape id A) := by
  intro T
  obtain ⟨U,enough,h⟩ := grid_request early after need center noD noO vz book
  have sub : U ⊆ retainedPool s := fun k hk =>
    mem_filter.mpr ⟨mem_univ _,(h k hk).1,(h k hk).2.1⟩
  have ok : ∀ k ∈ retainedPool s, Later.Grid.valid (id k) :=
    fun k hk => (mem_filter.mp hk).2.1
  refine (Later.actual_cover id (retainedPool s) ok (fun _ _ _ _ e => e) K q _
    hu check U sub enough).trans ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro A ha
    obtain ⟨mem,hU⟩ := member_of_subset_filter ha
    exact mem_filter.mpr ⟨mem,fun k hk => (h k (hU hk)).2.2⟩
  exact fun _ _ _ => Later.coeff_nonneg _ _ _

end Refresh

#print axioms Refresh.ordinary_cover
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
