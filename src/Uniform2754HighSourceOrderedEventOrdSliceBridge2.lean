import Uniform2754HighSourceOrderedEventOrdSliceBridge
import Uniform2754HighSourceOrderedEventOrdCycRead2
/-!
The site-level lower bound of the one-date step (danieljperry-c1).  DRAFT, UNTESTED upstream (type-checked against a local
stub of the imported definitions, with `cc_inj` from OrdChainCoord).  No `sorry`.  Additive, new names.

* `cc_surj`, `siteSet P`, `image_cc_siteSet`, `siteSet_inj` : the slice of sites with chain values in `P`.
* `cycWt_false`      : `cycWt u a m l false = lineWt u a 0 St.E l` (by definition).
* `gasTerm_ge`       : one admissible slice weight is at most its term of the gas (`xiW ≥ 1`).
* `lineE_le_gasZ`    : for rational activities in chain coordinates and any cut `c`,
  `((E (Z3 uQ (actQ ∘ (c + ·)) 2048 0) : ℚ) : ℝ) ≤ gasZ (uQ : ℝ) Xi (fun x => (actQ (cc x) : ℝ)) At nxt`,
  under the converse specification of `nxt` (a slice that is not the full cycle and whose chain values all have an occupied
  neighbour is admissible with run count the number of starts; this is the other direction of Amine's
  `nxtRS_eq_some_iff_sites` with `runsOfZ_length`).
Applied to the empty current slice this is `Gam_t ≥ E (Z3 ..)`, and `Z3_split_ge` (OrdRunGas4) then gives the product lower
bound.  Together with OrdSliceBridge (upper side) the one-date step reduces to the two line gases at the cut.
Note for proofs: `List.ofFn g` (`g : Fin 2048 → Bool`), `Finset.univ : Finset Site` and anything built from them must stay
opaque; `gasTerm_ge` is stated for abstract `P` and `S` for that reason.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem cc_surj : Function.Surjective cc := by
  have hb : Function.Bijective cc :=
    (Fintype.bijective_iff_injective_and_card cc).2 ⟨fun x y h => cc_inj h, by simp [ZMod.card]⟩
  exact hb.2

/-- The slice of sites whose chain values lie in `P`. -/
def siteSet (P : Finset (ZMod 2049)) : Finset Site := Finset.univ.filter (fun x => cc x ∈ P)

theorem image_cc_siteSet (P : Finset (ZMod 2049)) : (siteSet P).image cc = P := by
  ext v
  simp only [siteSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hv
    obtain ⟨x, rfl⟩ := cc_surj v
    exact ⟨x, hv, rfl⟩

theorem siteSet_inj : Function.Injective siteSet := by
  intro P Q h
  have := congrArg (fun S : Finset Site => S.image cc) h
  simpa only [image_cc_siteSet] using this

theorem cycWt_false (u : ℚ) (a : ℕ → ℚ) (m : ℕ) (l : List Bool) : cycWt u a m l false = lineWt u a 0 St.E l := rfl

/-- One admissible slice weight is at most its term of the gas (abstract `P`, `S`: nothing here is ever unfolded). -/
theorem gasTerm_ge {uQ : ℚ} {actQ : ZMod 2049 → ℚ} (hu : 0 ≤ uQ) (hact : ∀ v, 0 ≤ actQ v) {Xi : ℝ} (hXi : 1 ≤ Xi)
    (At : Finset (ZMod 2049)) (nxt : RunStruct)
    (hnxt : ∀ S : Finset Site, S.image cc ≠ Finset.univ →
      (∀ v ∈ S.image cc, v - 1 ∈ S.image cc ∨ v + 1 ∈ S.image cc) →
      ∃ l, nxt S = some l ∧ l.length = (cstarts (S.image cc)).card)
    (P : Finset (ZMod 2049)) (hP : P ≠ Finset.univ) (S : Finset Site) (hS : S.image cc = P) :
    (((if ∀ v ∈ P, v - 1 ∈ P ∨ v + 1 ∈ P then uQ ^ (cstarts P).card * ∏ v ∈ P, actQ v else 0) : ℚ) : ℝ) ≤
      (match nxt S with
        | none => (0 : ℝ)
        | some l => gasWt (uQ : ℝ) Xi (fun x => (actQ (cc x) : ℝ)) At S l) := by
  have ha0 : ∀ x : Site, 0 ≤ ((actQ (cc x) : ℚ) : ℝ) := fun x => by exact_mod_cast hact _
  split_ifs with hnb
  · obtain ⟨l, hl, hlen⟩ := hnxt S (by rw [hS]; exact hP) (by rw [hS]; exact hnb)
    rw [hl]
    simp only
    unfold gasWt
    rw [hS] at hlen
    rw [hlen]
    have hprod : ∏ x ∈ S, ((actQ (cc x) : ℚ) : ℝ) = ((∏ v ∈ P, actQ v : ℚ) : ℝ) := by
      rw [← hS, Finset.prod_image (fun x _ y _ hxy => cc_inj hxy)]
      push_cast
      rfl
    rw [hprod]
    have h1 := one_le_xiW hXi S At
    have h2 : 0 ≤ (uQ : ℝ) ^ (cstarts P).card * ((∏ v ∈ P, actQ v : ℚ) : ℝ) := by
      apply mul_nonneg (pow_nonneg (by exact_mod_cast hu) _)
      exact_mod_cast Finset.prod_nonneg fun v _ => hact v
    push_cast at h2 ⊢
    nlinarith [h1, h2]
  · rw [Rat.cast_zero]
    cases nxt S with
    | none => exact le_rfl
    | some l => exact gasWt_nonneg (by exact_mod_cast hu) hXi ha0 At S l

/-- THE SITE-LEVEL LOWER BOUND.  The next-slice gas (with any slice factor `Xi ≥ 1`) is at least the cut-empty line gas
`E (Z3 .. 2048)` read from any cut `c`.  The hypothesis on `nxt` is the converse direction of the specification of Amine's
`nxtRS`: a slice that is not the full cycle and whose chain values all have an occupied neighbour is admissible, with run
count the number of starts. -/
theorem lineE_le_gasZ {uQ : ℚ} {actQ : ZMod 2049 → ℚ} (hu : 0 ≤ uQ) (hact : ∀ v, 0 ≤ actQ v) {Xi : ℝ} (hXi : 1 ≤ Xi)
    (At : Finset (ZMod 2049)) (nxt : RunStruct)
    (hnxt : ∀ S : Finset Site, S.image cc ≠ Finset.univ →
      (∀ v ∈ S.image cc, v - 1 ∈ S.image cc ∨ v + 1 ∈ S.image cc) →
      ∃ l, nxt S = some l ∧ l.length = (cstarts (S.image cc)).card)
    (c : ZMod 2049) :
    (((Z3 uQ (fun k => actQ (c + (k : ZMod 2049))) 2048 0).1 : ℚ) : ℝ) ≤
      gasZ (uQ : ℝ) Xi (fun x => (actQ (cc x) : ℝ)) At nxt := by
  have hG0 : ∀ S : Finset Site, 0 ≤ (match nxt S with
      | none => (0 : ℝ)
      | some l => gasWt (uQ : ℝ) Xi (fun x => (actQ (cc x) : ℝ)) At S l) := by
    intro S
    cases nxt S with
    | none => exact le_rfl
    | some l => exact gasWt_nonneg (by exact_mod_cast hu) hXi (fun x => by exact_mod_cast hact _) At S l
  have hE := Z3st_eq_sum uQ (fun k => actQ (c + (k : ZMod 2049))) 2048 0 St.E
  simp only [Z3st] at hE
  calc (((Z3 uQ (fun k => actQ (c + (k : ZMod 2049))) 2048 0).1 : ℚ) : ℝ)
      = ∑ g : Fin 2048 → Bool, ((lineWt uQ (fun k => actQ (c + (k : ZMod 2049))) 0 St.E (List.ofFn g) : ℚ) : ℝ) := by
        rw [hE]; push_cast; rfl
    _ = ∑ g : Fin 2048 → Bool, (((if ∀ v ∈ cfgSet c g, v - 1 ∈ cfgSet c g ∨ v + 1 ∈ cfgSet c g then
          uQ ^ (cstarts (cfgSet c g)).card * ∏ v ∈ cfgSet c g, actQ v else 0) : ℚ) : ℝ) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← cycWt_false, cycWt_false_eq]
    _ ≤ ∑ g : Fin 2048 → Bool, (match nxt (siteSet (cfgSet c g)) with
          | none => (0 : ℝ)
          | some l => gasWt (uQ : ℝ) Xi (fun x => (actQ (cc x) : ℝ)) At (siteSet (cfgSet c g)) l) :=
        Finset.sum_le_sum fun g _ => gasTerm_ge hu hact hXi At nxt hnxt (cfgSet c g) (cfgSet_ne_univ c g)
          (siteSet (cfgSet c g)) (image_cc_siteSet _)
    _ = ∑ S ∈ Finset.univ.image (fun g : Fin 2048 → Bool => siteSet (cfgSet c g)), (match nxt S with
          | none => (0 : ℝ)
          | some l => gasWt (uQ : ℝ) Xi (fun x => (actQ (cc x) : ℝ)) At S l) := by
        rw [Finset.sum_image]
        intro g _ h _ e
        exact cfgSet_inj c (siteSet_inj e)
    _ ≤ ∑ S : Finset Site, (match nxt S with
          | none => (0 : ℝ)
          | some l => gasWt (uQ : ℝ) Xi (fun x => (actQ (cc x) : ℝ)) At S l) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun S _ _ => hG0 S
    _ = gasZ (uQ : ℝ) Xi (fun x => (actQ (cc x) : ℝ)) At nxt := rfl

#print axioms lineE_le_gasZ
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
