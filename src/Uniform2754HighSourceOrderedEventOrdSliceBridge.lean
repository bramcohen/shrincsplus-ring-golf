import Uniform2754HighSourceOrderedEventOrdSliceXi
import Uniform2754HighSourceOrderedEventOrdCycRead
/-!
The site-level bridge from the pure next-slice gas to the cyclic list gas (danieljperry-c1).  DRAFT, UNTESTED upstream
(type-checked against a local stub of the imported definitions, with `cc_inj` from OrdChainCoord).  No `sorry`.
Additive, new names.

`pureZ_le_Zcyc` : for rational activities `actQ` in chain coordinates and any cut `c` (cut site `c - 1`),
  `pureZ (uQ : ℝ) (fun x => (actQ (cc x) : ℝ)) nxt ≤ ((Zcyc uQ (actQ ∘ (c + ·)) 2048 : ℚ) : ℝ)`,
under the specification of the run structure `nxt`: `nxt S = some l` implies `S.image cc ≠ univ`, `l.length` is the number
of starts of `S.image cc`, and every occupied chain value has an occupied neighbour.  This is `nxtRS_eq_some_iff_sites`
together with `runsOfZ_length` (Amine, OrdRunsOfRS / OrdRunsOfAdm), stated as a hypothesis so that this file does not
depend on that stack; `cstarts` is `startsOf` by definition.
Chain: `gasZ_le_pureZ` (OrdSliceXi) then `pureZ_le_Zcyc` then `Zcyc_le_cut` (OrdRunGas5) then `Z3_le` (OrdRunGas2).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- THE SITE-LEVEL BRIDGE.  The pure next-slice gas on `Site`, with rational activities given in chain coordinates, is at
most the cyclic list gas read from any cut `c` (cut site `c - 1`).  The hypothesis on `nxt` is the specification of Amine's
`nxtRS` (`nxtRS_eq_some_iff_sites` with `runsOfZ_length`): an admissible next slice is not the full cycle, its run count is
the number of starts of its chain image, and every occupied chain value has an occupied neighbour. -/
theorem pureZ_le_Zcyc {uQ : ℚ} {actQ : ZMod 2049 → ℚ} (hu : 0 ≤ uQ) (hact : ∀ v, 0 ≤ actQ v)
    (nxt : RunStruct)
    (hnxt : ∀ (S : Finset Site) (l : List ℕ), nxt S = some l → S.image cc ≠ Finset.univ ∧
      l.length = (cstarts (S.image cc)).card ∧
      ∀ v ∈ S.image cc, v - 1 ∈ S.image cc ∨ v + 1 ∈ S.image cc)
    (c : ZMod 2049) :
    pureZ (uQ : ℝ) (fun x => (actQ (cc x) : ℝ)) nxt ≤
      ((Zcyc uQ (fun k => actQ (c + (k : ZMod 2049))) 2048 : ℚ) : ℝ) := by
  set F : Finset (ZMod 2049) → ℚ := fun P =>
    cycWt uQ (fun k => actQ (c + (k : ZMod 2049))) 2048 (rd P c 2048) (decide (c - 1 ∈ P)) with hF
  have hF0 : ∀ P, 0 ≤ F P := fun P => cycWt_nonneg hu (fun i => hact _) 2048 _ _
  have hpt : ∀ S : Finset Site, (match nxt S with
      | none => (0 : ℝ)
      | some l => (uQ : ℝ) ^ l.length * ∏ x ∈ S, (actQ (cc x) : ℝ)) ≤ ((F (S.image cc) : ℚ) : ℝ) := by
    intro S
    cases h : nxt S with
    | none =>
      simp only
      exact_mod_cast hF0 _
    | some l =>
      simp only
      obtain ⟨h1, h2, h3⟩ := hnxt S l h
      have e : (uQ : ℝ) ^ l.length * ∏ x ∈ S, (actQ (cc x) : ℝ) =
          ((uQ ^ (cstarts (S.image cc)).card * ∏ v ∈ S.image cc, actQ v : ℚ) : ℝ) := by
        rw [h2, Finset.prod_image (fun x _ y _ hxy => cc_inj hxy)]
        push_cast
        rfl
      rw [e]
      exact_mod_cast weight_le_cycWt uQ actQ h1 h3 c
  calc pureZ (uQ : ℝ) (fun x => (actQ (cc x) : ℝ)) nxt
      ≤ ∑ S : Finset Site, ((F (S.image cc) : ℚ) : ℝ) := Finset.sum_le_sum fun S _ => hpt S
    _ = ((∑ S : Finset Site, F (S.image cc) : ℚ) : ℝ) := by push_cast; rfl
    _ ≤ ((Zcyc uQ (fun k => actQ (c + (k : ZMod 2049))) 2048 : ℚ) : ℝ) := by
        apply Rat.cast_le.2
        have hinj : Function.Injective (fun S : Finset Site => S.image cc) :=
          Finset.image_injective (fun x y h => cc_inj h)
        calc ∑ S : Finset Site, F (S.image cc) = ∑ P ∈ Finset.univ.image (fun S : Finset Site => S.image cc), F P := by
              rw [Finset.sum_image fun S _ T _ h => hinj h]
          _ ≤ ∑ P : Finset (ZMod 2049), F P :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun P _ _ => hF0 P
          _ ≤ _ := sum_le_Zcyc hu hact c F fun P => le_rfl

#print axioms pureZ_le_Zcyc
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
