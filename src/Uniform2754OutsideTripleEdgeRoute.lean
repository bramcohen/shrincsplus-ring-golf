import Uniform2754OutsideTripleEdgeIncoming
import Uniform2754HighSourceRoutes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Contacts Batch Finset Uniform2754.HighSource
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

def pricePattern (n : ℕ) (u : Pattern) :=
  Uniform2754.HighSource.sizeFactor u.route.length * (1/2:ℚ)^u.bits * tailRatio n ^ (u.degree-7)

def pricedMenu (k : Fin 3) (n i h : ℕ) (hh : h ≤ 11) (x : Ticket) :=
  ((Uniform2754.HighSource.menu k n i h hh x).filter (fun xs => 7 ≤ xs.length)).image Uniform2754.HighSource.code

def unpaid (k : Fin 3) (n i h : ℕ) (hh : h ≤ 11) (x : Ticket) :=
  ∑ u ∈ (pricedMenu k n i h hh x).filter (fun u => ¬ u.route.length ≤ 11), pricePattern n u

def shapesThrough (n : ℕ) (C : ℕ → ℕ) :=
  ∑ m ∈ Icc 7 11,(C m:ℚ) * (Uniform2754.HighSource.sizeFactor m * tailRatio n ^ (m-7))

theorem routeBound (k : Fin 3) (n i h : ℕ) (hh : h ≤ 11) (x : Ticket)
    (C : ℕ → ℕ) (lim : ∀ m ∈ Icc 7 11, (templates h m).card ≤ C m) :
    patternSum k n i h hh x ≤ shapesThrough n C + unpaid k n i h hh x := by
  let M := pricedMenu k n i h hh x
  change (∑ u ∈ M, pricePattern n u) ≤ _
  rw [←sum_filter_add_sum_filter_not M (fun u => u.route.length ≤ 11)]
  apply add_le_add _ le_rfl
  let S := M.filter (fun u => u.route.length ≤ 11)
  have images (u : Pattern) (hu : u ∈ S) : u.route.length ∈ Icc 7 11 := by
    obtain ⟨m,v⟩ := mem_filter.mp hu
    obtain ⟨xs,t,rfl⟩ := mem_image.mp m
    refine mem_Icc.mpr ⟨?_,v⟩
    simpa only [Uniform2754.HighSource.code,List.length_map] using (mem_filter.mp t).2
  have regular (u : Pattern) (hu : u ∈ S) := patternRegular (k:=k) (n:=n) (i:=i) (h:=h)
    (x:=x) hh u (show u ∈ (Uniform2754.HighSource.menu k n i h hh x).image
      Uniform2754.HighSource.code from image_mono Uniform2754.HighSource.code (filter_subset _ _) (mem_filter.mp hu).1)
    (Or.inr (mem_filter.mp hu).2)
  rw [←sum_fiberwise_of_maps_to images,shapesThrough]
  apply sum_le_sum
  intro m hm
  let T := S.filter fun u => u.route.length=m
  have mapped (u : Pattern) (hu : u ∈ T) : u.route ∈ templates h m := by
    obtain ⟨q,e⟩ := mem_filter.mp hu
    rw [←e]
    exact (regular u q).2.2.2.2.2
  have inject : Set.InjOn Pattern.route ↑T := by
    intro u hu v hv eq
    obtain ⟨a,b,c,_⟩ := regular u (mem_filter.mp hu).1
    obtain ⟨d,e,g,_⟩ := regular v (mem_filter.mp hv).1
    cases u;cases v;simp_all
  have card : T.card ≤ C m := (card_le_card_of_injOn _ mapped inject).trans (lim m hm)
  have each (u : Pattern) (hu : u ∈ T) :
      pricePattern n u = Uniform2754.HighSource.sizeFactor m * tailRatio n ^ (m-7) := by
    obtain ⟨q,e⟩ := mem_filter.mp hu
    obtain ⟨_,d,z,_⟩ := regular _ q
    simp [pricePattern,d,z,e]
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card)
  unfold Uniform2754.HighSource.sizeFactor tailRatio
  split <;> positivity

#print axioms routeBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
