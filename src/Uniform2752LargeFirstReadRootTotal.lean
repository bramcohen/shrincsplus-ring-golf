import Uniform2752LargeFirstReadRootLimit
import Uniform2752LargeFirstReadRootProduct

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X Y I M : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]

omit [DecidableEq I] [Fintype X] in
theorem union_sites (first : Y → Finset X) (site : I → M → Finset X)
    (y : Y) (a : I → M) :
    univ.biUnion (unionChoice first site (y,a)) =
      first y ∪ univ.biUnion (fun i => site i (a i)) := by
  ext x
  simp [unionChoice,Sum.exists]

/-- Eliminate all selections against the same vector of prices. The list
used by the flat expansion runs from latest to earliest. -/
theorem root_total (B : Finset Y) (first : Y → Finset X) (fee : Y → ℚ)
    (D : I → Finset M) (site : I → M → Finset X) (w : I → M → ℚ)
    (v : Root X) (u : I → Root X)
    (one : ∀ U, v.coeff U = menuCoefficient B first fee U)
    (many : ∀ i U, (u i).coeff U = menuCoefficient (D i) (site i) (w i) U)
    (E : X → X → Prop) (is : List (Unit ⊕ I))
    (nd : is.Nodup) (all : is.toFinset = univ)
    (ok : ∀ y ∈ B, ∀ a ∈ Fintype.piFinset D, compatible E (unionChoice first site (y,a)) is)
    (common : ∀ i, (u i).edge = v.edge)
    (left right : List (Root X))
    (order : (is.map (rootAt v u)).reverse = left ++ v :: right)
    (b inc P : X → ℚ) (hb : ∀ x, 0 ≤ b x) (hi : ∀ x, 0 ≤ inc x)
    (price : ∀ x, finalBase right (fun x => finalBase left b x + inc x) x ≤ P x)
    (ord : ∀ z ∈ left ++ right, selective z P)
    (joint : v.simultaneous P inc) (R : Finset X) :
    (∑ y ∈ B, ∑ a ∈ Fintype.piFinset D, (fee y * ∏ i, w i (a i)) *
      cappedDirect E b v.edge R (first y ∪ univ.biUnion (fun i => site i (a i)))) ≤
      (left.map Root.H).prod * v.H * (right.map Root.H).prod * plain P R := by
  have nn (A) : 0 ≤ cappedDirect E b v.edge R A := by
    unfold cappedDirect
    split
    · exact sum_nonneg fun f _ => charge_nonneg hb v.hd _ f
    · exact le_rfl
  have eq (z) (hz : z ∈ is.map (rootAt v u)) : z.edge = v.edge := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    cases i with
    | inl => rfl
    | inr i => exact common i
  simp_rw [← union_sites]
  refine (integrate_product B first fee D site w v u one many E is nd all ok _ nn).trans ?_
  apply (flat_le E b v.edge _ hb eq R).trans
  rw [order]
  exact mixed_limit left right v b inc P hb hi price ord joint R

#print axioms root_total
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
