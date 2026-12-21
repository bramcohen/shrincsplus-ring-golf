import Uniform2754ChainRepairGapVectorPolynomial

/-! Encode a legal match by its two sets of marked tiles. A source on the left
pairs with a target on the right, and conversely. Each side is used at most once. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset
open scoped Classical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 1300000

namespace GapEdges
variable {l : List Spot} {w : Finset Spot}

def targetSide (z : Spot) := decide (512 < z.2)
def sourceSide (t : Spot) := decide (t.2 = 0)

theorem matchedSide {t z : Spot} (h : sideOf t z) : sourceSide t = targetSide z := by
  rcases h.2 with ⟨left,high⟩ | ⟨right,low⟩
  · simp [sourceSide,targetSide,left,high]
  · have nz : t.2 ≠ 0 := by have := size_pos t.1; omega
    simp [sourceSide,targetSide,nz,not_lt.mpr low.le]

private def pick (l : List Spot) (P : Spot → Prop) : Spot :=
  if h : ∃ t ∈ l, P t then h.choose else (0,0)

private theorem from_eq_pick (ok : legal l w) {z : Spot} (hz : z ∈ w) :
    fromTile l w z = pick l (fun t => sideOf t z) := by
  obtain ⟨_,mem,side⟩ := ok.2.2 z hz
  have witness : ∃ t ∈ l, sideOf t z := ⟨_,mem,side⟩
  rw [fromTile,if_pos hz,dif_pos witness,pick,dif_pos witness]

theorem target_injective (ok : legal l w) : Set.InjOn targetSide (w : Set Spot) := by
  intro x hx y hy e
  have nx : x.2 ≠ 512 := by
    rcases (ok.2.2 x hx).2.2.2 with h|h <;> omega
  have ny : y.2 ≠ 512 := by
    rcases (ok.2.2 y hy).2.2.2 with h|h <;> omega
  have same : (512 < x.2) ↔ (512 < y.2) := by simpa [targetSide] using e
  have predicates : (fun t => sideOf t x) = (fun t => sideOf t y) := by
    funext t
    apply propext
    unfold sideOf
    have other : x.2 < 512 ↔ y.2 < 512 := by omega
    rw [same,other]
  apply ok.2.1 hx hy
  rw [from_eq_pick ok hx,from_eq_pick ok hy,predicates]

theorem source_injective (ok : legal l w) : Set.InjOn sourceSide (sources l w : Set Spot) := by
  intro a ha b hb e
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  rw [matchedSide (ok.2.2 x hx).2.2,matchedSide (ok.2.2 y hy).2.2] at e
  exact congrArg _ (target_injective ok hx hy e)

theorem sameSides (ok : legal l w) :
    (sources l w).image sourceSide = w.image targetSide := by
  rw [sources,image_image]
  exact image_congr fun z hz => matchedSide (ok.2.2 z hz).2.2

#print axioms target_injective
#print axioms source_injective
#print axioms sameSides
end GapEdges

namespace Grouped
open GapEdges

def masks (a : Shape) :=
  (a.marks.toFinset.powerset ×ˢ a.marks.toFinset.powerset).filter fun p =>
    (∀ t ∈ p.1, t.1 < 10 ∧ (t.2 = 0 ∨ t.2 = size t.1)) ∧
    (∀ z ∈ p.2, z.1 = 10 ∧ z.2 ≠ 512) ∧
    Set.InjOn sourceSide (p.1 : Set Spot) ∧ Set.InjOn targetSide (p.2 : Set Spot) ∧
    p.1.image sourceSide = p.2.image targetSide

def maskPrice (a : Shape) (B : Spot → ℚ) (k d : ℕ) (p : Finset Spot × Finset Spot) :=
  (∏ t ∈ p.1, (1/2:ℚ)^(10-t.1)) *
    SheetMass.polynomial B (a.marks.filter fun t => decide (t ∉ p.1)) k d

theorem momentMasks (a : Shape) {B : Spot → ℚ} (nb : ∀ t, 0 ≤ B t) (k d : ℕ) :
    moment a B k d ≤ ∑ p ∈ masks a, maskPrice a B k d p := by
  let tag (w : Finset Spot) := (sources a.marks w,w)
  have sub : (matchesFor a).image tag ⊆ masks a := by
    intro p hp
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
    have ok := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr ?_,mem_powerset.mpr ok.1⟩,
      ?_,?_,source_injective ok,target_injective ok,sameSides ok⟩
    · intro t ht
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      exact List.mem_toFinset.mpr (ok.2.2 z hz).2.1
    · intro t ht
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      obtain ⟨lt,side⟩ := (ok.2.2 z hz).2.2
      exact ⟨lt,side.imp And.left And.left⟩
    · intro z hz
      refine ⟨(ok.2.2 z hz).1,?_⟩
      rcases (ok.2.2 z hz).2.2.2 with h|h <;> omega
  have inj : Set.InjOn tag (matchesFor a : Set (Finset Spot)) :=
    fun _ _ _ _ e => congrArg Prod.snd e
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := maskPrice a B k d) sub ?_)
  · rw [sum_image inj,moment]
    refine le_of_eq (sum_congr rfl fun w hw => ?_)
    have ok := (mem_filter.mp hw).2
    simp only [maskPrice,tag,sources,GapEdges.survivors,aliasWeight]
    rw [prod_image ok.2.1,prod_pow_eq_pow_sum]
  · intro p _ _
    exact mul_nonneg (prod_nonneg fun _ _ => by positivity) (SheetMass.polynomialNN nb _ _ _)

#print axioms momentMasks
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
