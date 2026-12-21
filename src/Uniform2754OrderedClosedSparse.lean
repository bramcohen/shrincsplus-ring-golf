import Uniform2754OrderedLaneBoxes
import Uniform2754ChainOrderedProofNative
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
open Contacts Paired Paired.Forest Finset
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {k : Fin 3} {A T : Finset (Core k)} {d i j lag m : ℕ} {w : Path} {M : ℚ}

def fill (d : ℕ) (x : Core k) (z : Bits (44-d)) :=
  patchCore d x (x.1,fun r => if h : d ≤ r.val then z ⟨r.val-d,by omega⟩ else false)

theorem tailRead (hi : d ≤ 44) (x : Core k) (z : Bits (44-d)) (r : Fin (44-d)) :
    (fill d x z).2 ⟨d+r.val,by omega⟩ = z r := by
  simp [fill,patchCore]

theorem closedSparse (hi : d ≤ 44) (h : Closed (routeOf k) A d) :
    Sparse (routeOf k) blank A d A.card := by
  intro S sub same
  let f : (↥S × Bits (44-d)) → ↥A := fun u =>
    ⟨fill d u.1.val u.2,h _ (sub u.1.property) _ (patchPrefix _ _ _)⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨x,hx⟩,z⟩ ⟨⟨y,hy⟩,u⟩ e
    have a : fill d x z = fill d y u := congrArg Subtype.val e
    have key := congrArg Prod.fst a
    refine Prod.ext (Subtype.ext (Prod.ext key ?_)) ?_
    · funext r
      by_cases q : r.val < d
      · simpa [fill,patchCore,q] using congrArg (fun v : Core k => v.2 r) a
      simpa [routeOf] using (same x hx y hy).2 r.val (by omega) r.isLt
    funext r
    change z r = u r
    rw [←tailRead hi x z r,←tailRead hi y u r,a]
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,bitCount] at bound
  exact_mod_cast bound
#print axioms closedSparse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
