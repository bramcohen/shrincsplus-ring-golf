import Uniform2754CompleteAgree
import Uniform2754CompleteEnlarge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

namespace Coins.Density

variable {s t : ℕ} {S : Finset Seed} {M : ℚ}

/-- The two terminal bits are free in a stable pool. Recover their
factor of four before using the 44-bit sparse certificate. -/
theorem atSiteBound (hs : s ≤ 36) (ok : Coins.stable S)
    (cert : ∀ y : Site, Sparse play blank (S.filter fun x => (play x).site s = y) s M) :
    bounded s S (M / 2^46) := by
  intro z
  let U := fiber S z ×ˢ (univ : Finset Coins.Pair)
  let f := fun p : Seed × Coins.Pair => rotate p.1 p.2
  have eq (x : Seed) (m : x ∈ fiber S z) : key s x = z := (mem_filter.mp m).2
  have inj : Set.InjOn f U := by
    rintro ⟨x,p⟩ hx ⟨y,q⟩ hy e
    have ee : key s x = key s y :=
      (eq _ (mem_product.mp hx).1).trans (eq _ (mem_product.mp hy).1).symm
    have bits : taps x.2 = taps y.2 :=
      Prod.ext (congrFun (congrArg Prod.snd ee) ⟨1,by omega⟩)
        (congrFun (congrArg Prod.snd ee) ⟨0,by omega⟩)
    change rotate x p = rotate y q at e
    refine Prod.ext ?_ (show p=q from congrArg (fun a : Seed => taps a.2) e)
    rw [← Coins.twice x p,e,bits,Coins.twice]
  have sub : U.image f ⊆ S.filter (fun x => (play x).site s = z.1) := by
    intro a ha
    obtain ⟨⟨x,p⟩,m,rfl⟩ := mem_image.mp ha
    have h := (mem_product.mp m).1
    refine mem_filter.mpr ⟨ok x (mem_filter.mp h).1 p,?_⟩
    change motion (swapEnds x.2 p) x.1 s = z.1
    rw [swapSite _ _ _ (by omega)]
    exact congrArg Prod.fst (eq x h)
  have u := cert z.1 _ sub (by
    intro a ha b hb
    obtain ⟨⟨x,p⟩,m,rfl⟩ := mem_image.mp ha
    obtain ⟨⟨y,q⟩,l,rfl⟩ := mem_image.mp hb
    refine ⟨rfl,?_⟩
    intro i lo hi
    change bitAt (swapEnds x.2 p) i = bitAt (swapEnds y.2 q) i
    rw [swapBit _ _ hi,swapBit _ _ hi]
    exact (agree hs ((eq x (mem_product.mp m).1).trans (eq y (mem_product.mp l).1).symm)).dir i lo)
  rw [card_image_of_injOn inj] at u
  unfold U at u
  rw [card_product,card_univ,show Fintype.card Coins.Pair = 4 by decide,Nat.cast_mul,
    Nat.cast_ofNat] at u
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right u (by positivity))
  rw [mul_assoc _ ((2:ℚ)^(44-s)),←pow_add,show 44-s+s=44 by omega]
  ring

theorem pinBound (hs : s ≤ 36) (ok : Coins.stable S) (ht : t ≤ s)
    (old : Sparse play blank S t M) {x : Site} (pos : ∀ a ∈ S,(play a).site t = x) :
    bounded s S (M * Reentry.Partial.siteRate (s-t) / 2^46) := by
  apply atSiteBound hs ok
  intro y
  exact Reentry.Partial.pin old (filter_subset _ _) ht (by omega)
    (fun a ha => pos a (mem_filter.mp ha).1) (fun a ha => (mem_filter.mp ha).2)

#print axioms pinBound
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
