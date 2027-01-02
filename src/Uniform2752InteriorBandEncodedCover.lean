import Uniform2752InteriorBandFirstLists
import Uniform2752InteriorBandListCover

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstLists
open Finset Large
open scoped Classical
noncomputable section
set_option autoImplicit false


section
variable {ι : Type} {J : Finset ι} {n : ℕ} {x : ι → Arc} (a : FirstLists ι J x n)
  {A : Finset Arc}

theorem mon_live (seen : ι → Prop) (large : ∀ i ∈ a.fixed A, seen i)
    (q : Fin (a.k A) → Marker)
    (small : ∀ t, seen (a.enc.index (a.len A) (a.fixed A) q t)) :
    ∀ i ∈ a.mon A q, seen i := by
  classical
  intro i hi
  rcases Finset.mem_union.mp hi with h|h
  · exact large i h
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
  exact small t
end

variable {ι : Type} {J : Finset ι} {n : ℕ} {x : ι → Arc} (a : FirstLists ι J x n)
  {H : Type} [Fintype H] {p : Tapes H} {f : FrameOf} {A : Finset Arc}

theorem physical (j : ℕ) (hj : j ≤ 27)
    (joined : Joined p (46-(j+1)) (j+1) f.site) (unseen : ¬ Visited p (j+1) f.site)
    (K : ℕ → ℕ) (known : ∀ s, 1 ≤ s → s ≤ 43 → (Wave.known p s).card ≤ K s)
    (ha : A ∈ a.sets) (eq : covered A = covered (pool f p (j+1))) (c : ℕ)
    (budget : c ≤ demand K (Fintype.card H) (fun h => (resid h (gaps A)).card) -
      4 * eta (gaps A))
    (legal : a.k A = 0 ∨ 8 * (a.k A-1) < c)
    (cells : a.G A = gaps A) (den : a.denom A = denominator c (a.k A))
    (incl : supported (a.k A) (occupied f p (j+1)) ⊆ a.lists A)
    (seen : ι → Prop) (large : ∀ i ∈ a.fixed A, seen i)
    (small : ∀ i : Fin n, ∀ q ∈ occupied f p (j+1), ∀ m : Fin (n+1), ∀ r : Fin n,
      Small.inside q → seen (a.enc.tag ((i,q),m,r))) :
    1 ≤ ∑ m ∈ a.markers, if ∀ i ∈ m, seen i then a.coeff m else 0 := by
  refine physical_cover j hj joined unseen K known eq c budget legal (a.mon A) a.markers
    (a.enc.injective (a.len A) (a.sub A)).injOn (fun q hq => a.mem ha (incl hq)) _ ?_ ?_
  · intro m _
    split
    · exact a.coeff0 m
    exact le_rfl
  intro q hq
  obtain ⟨ord,interior⟩ := mem_filter.mp hq
  have live := a.mon_live seen large q
    (fun t => small _ _ ((ordered_distinct ord).1 t) _ _ (interior t))
  rw [if_pos live,a.coeff_eq ha q,value,cells,den]

end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstLists
