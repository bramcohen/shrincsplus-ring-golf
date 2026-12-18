import Uniform2754OrdinaryHistoryProbeTreeInterior
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

def position (w : Path) (lo : 36≤t) (e : ↥(internal (45-t))) : ↥(entire w) :=
  have h := (inside _ _).mp e.property
  ⟨(⟨t+1+layer e.val-36,by omega⟩,parentAt e.val (Sibling w t)),
    mem_filter.mpr ⟨mem_univ _,parentFront w e.val lo h⟩⟩

theorem distinctParent (x : Site) (e f : Boundary) (g : layer e=layer f) (k : layer f≤9)
    (u : parentAt e x=parentAt f x) : e=f := by
  apply distinctIndex e f g
  have i := indexBound e
  have j := indexBound f
  have h : 2^layer f ≤ (512:ℕ) := Nat.pow_le_pow_right (by decide) k
  rw [g] at i
  have s := congrArg Fin.val u
  simp only [parentAt,g] at s
  omega

theorem positionInj (w : Path) (lo : 36≤t) : Function.Injective (position w lo) := by
  intro e f h
  have u := congrArg (fun x : ↥(entire w) => x.val.1.val) h
  have v := congrArg (fun x : ↥(entire w) => x.val.2) h
  have k := (inside _ _).mp f.property
  simp only [position] at u v
  exact Subtype.ext (distinctParent _ _ _ (by omega) (by omega) v)

def sitesOf (w : Path) (lo : 36≤t) := univ.image (position w lo)

theorem positions (w : Path) (lo : 36≤t) :
    (sitesOf w lo).card + (45-t+1) = 2^(45-t) := by
  rw [sitesOf,card_image_of_injective _ (positionInj _ _),card_univ,Fintype.card_coe,layerCount]

#print axioms positions
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
