import Uniform2754HighSourceOrderedEventOrdSliceBridge
import Uniform2754HighSourceOrderedEventOrdCycRead3
import Uniform2754HighSourceOrderedEventOrdCycRead2
/-!
The site-level forced-site bridge, for the first-occupied terms of the slice factor (danieljperry-c1).  DRAFT, UNTESTED
upstream (type-checked against a local stub of the imported definitions, with `cc_inj` from OrdChainCoord).  No `sorry`.
Additive, new names.

* `pureZat u a nxt x0` : the pure gas (no slice factor) over the slices containing the site `x0`.
* `pureZat_le`         : with the cut at `x0` (`c = cc x0 + 1`), for rational activities `actQ` in chain coordinates,
  `pureZat (uQ : ℝ) (cast actQ ∘ cc) nxt x0 ≤ ((actQ (cc x0) * O2 (Z3 uQ (update (actQ ∘ (cc x0 + 1 + ·)) 2048 1) 2049 0) : ℚ) : ℝ)`,
  under the specification of `nxt` (as in OrdSliceBridge).
Use: the first-occupied term of the slice factor at the window site `x_k` (Amine's OrdFirstOcc) is `pureZat` with the
activities of `x_1 .. x_(k-1)` zeroed; its bound is the activity of `x_k` times an `O2` line gas, which `Z3_le` bounds with
`f, th ≥ 1` on every line site (the forced site is the cut, not a line site, so nothing is floored there).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- The pure gas restricted to the slices containing the site `x0` (a forced-occupied site). -/
def pureZat (u : ℝ) (a : Site → ℝ) (nxt : RunStruct) (x0 : Site) : ℝ :=
  ∑ S' : Finset Site, if x0 ∈ S' then (match nxt S' with
    | none => (0 : ℝ)
    | some l => u ^ l.length * ∏ x ∈ S', a x) else 0

/-- THE FORCED-SITE BRIDGE.  With the cut at `x0` (`c = cc x0 + 1`), the pure gas over the slices containing `x0` is at
most the activity of `x0` times the `O2` line gas on the other 2048 sites with the virtual site. -/
theorem pureZat_le {uQ : ℚ} {actQ : ZMod 2049 → ℚ} (hu : 0 ≤ uQ) (hu1 : uQ ≤ 1) (hact : ∀ v, 0 ≤ actQ v)
    (nxt : RunStruct)
    (hnxt : ∀ (S : Finset Site) (l : List ℕ), nxt S = some l → S.image cc ≠ Finset.univ ∧
      l.length = (cstarts (S.image cc)).card ∧
      ∀ v ∈ S.image cc, v - 1 ∈ S.image cc ∨ v + 1 ∈ S.image cc)
    (x0 : Site) :
    pureZat (uQ : ℝ) (fun x => (actQ (cc x) : ℝ)) nxt x0 ≤
      ((actQ (cc x0) * (Z3 uQ (Function.update (fun k => actQ (cc x0 + 1 + (k : ZMod 2049))) 2048 1) 2049 0).2.2 : ℚ) : ℝ) := by
  set c : ZMod 2049 := cc x0 + 1 with hc
  have hc1 : c - 1 = cc x0 := by rw [hc]; ring
  set F : Finset (ZMod 2049) → ℚ := fun P => if c - 1 ∈ P then
    cycWt uQ (fun k => actQ (c + (k : ZMod 2049))) 2048 (rd P c 2048) true else 0 with hF
  have hF0 : ∀ P, 0 ≤ F P := by
    intro P
    simp only [hF]
    split_ifs
    · exact cycWt_nonneg hu (fun i => hact _) 2048 _ _
    · exact le_rfl
  have hpt : ∀ S : Finset Site, (if x0 ∈ S then (match nxt S with
      | none => (0 : ℝ)
      | some l => (uQ : ℝ) ^ l.length * ∏ x ∈ S, (actQ (cc x) : ℝ)) else 0) ≤ ((F (S.image cc) : ℚ) : ℝ) := by
    intro S
    split_ifs with hx
    · cases h : nxt S with
      | none =>
        simp only
        exact_mod_cast hF0 _
      | some l =>
        simp only
        obtain ⟨h1, h2, h3⟩ := hnxt S l h
        have hmem : c - 1 ∈ S.image cc := by rw [hc1]; exact Finset.mem_image_of_mem cc hx
        have e : (uQ : ℝ) ^ l.length * ∏ x ∈ S, (actQ (cc x) : ℝ) =
            ((uQ ^ (cstarts (S.image cc)).card * ∏ v ∈ S.image cc, actQ v : ℚ) : ℝ) := by
          rw [h2, Finset.prod_image (fun x _ y _ hxy => cc_inj hxy)]
          push_cast
          rfl
        rw [e]
        apply Rat.cast_le.2
        rw [weight_eq_cycWt uQ actQ h1 h3 c]
        simp only [hF, hmem, ↓reduceIte]
        exact le_rfl
    · exact_mod_cast hF0 _
  have hinj : Function.Injective (fun S : Finset Site => S.image cc) :=
    Finset.image_injective (fun x y h => cc_inj h)
  calc pureZat (uQ : ℝ) (fun x => (actQ (cc x) : ℝ)) nxt x0
      ≤ ∑ S : Finset Site, ((F (S.image cc) : ℚ) : ℝ) := Finset.sum_le_sum fun S _ => hpt S
    _ = ((∑ S : Finset Site, F (S.image cc) : ℚ) : ℝ) := by push_cast; rfl
    _ ≤ _ := by
        apply Rat.cast_le.2
        calc ∑ S : Finset Site, F (S.image cc) = ∑ P ∈ Finset.univ.image (fun S : Finset Site => S.image cc), F P := by
              rw [Finset.sum_image fun S _ T _ h => hinj h]
          _ ≤ ∑ P : Finset (ZMod 2049), F P :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun P _ _ => hF0 P
          _ ≤ actQ (c - 1) * (Z3 uQ (Function.update (fun k => actQ (c + (k : ZMod 2049))) 2048 1) 2049 0).2.2 :=
              sum_cut_le hu hu1 hact c F fun P => le_rfl
          _ = _ := by rw [hc1]

#print axioms pureZat_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
