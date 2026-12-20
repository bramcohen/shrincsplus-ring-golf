import Uniform2754HighSourceOrderedEventOrdRunGas7
import Uniform2754HighSourceOrderedEventOrdSliceBridge3
import Uniform2754HighSourceOrderedEventOrdSliceRS
/-!
The forced-site bridge in the exact form (danieljperry-c1).  Additive, new names.  No `sorry`.  No blanket Mathlib import.

OrdSliceBridge3 bounds the pure gas over the slices containing a forced site `x0` by the activity of `x0` times an `O2`
line gas with a free virtual site.  Here the same sums are bounded by the exact cut-occupied term of OrdRunGas7:
`a (cc x0) * O2 (Z3b u a (u, 1, 1) 2048 0)` on the sites `cc x0 + 1, .., cc x0 + 2048` (`sum_cut_le_B`, `pureZat_le_B`,
and `pureZat_le_RS_B` for `nxt = nxtRS`).  The certificate for this term is `Z3b_cut_le`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-! ### The forced-site bridge, exact form -/

/-- `sum_cut_le` in the exact form: the cut-occupied line gas with end weight `(u, 1, 1)`, no virtual site. -/
theorem sum_cut_le_B {u : ℚ} {act : ZMod 2049 → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hact : ∀ v, 0 ≤ act v) (c : ZMod 2049)
    (W : Finset (ZMod 2049) → ℚ)
    (hW : ∀ P, W P ≤ if c - 1 ∈ P then
      cycWt u (fun k => act (c + (k : ZMod 2049))) 2048 (rd P c 2048) true else 0) :
    ∑ P : Finset (ZMod 2049), W P ≤
      act (c - 1) * (Z3b u (fun k => act (c + (k : ZMod 2049))) (u, 1, 1) 2048 0).2.2 := by
  refine (sum_le_cycTrue hu hact c W hW).trans ?_
  have := Zcyc_true_le_B hu hu1 (a := fun k => act (c + (k : ZMod 2049))) (fun i => hact _) 2048
  rwa [show act (c - 1) = act (c + ((2048 : ℕ) : ZMod 2049)) by rw [last_eq]]

/-- THE FORCED-SITE BRIDGE, exact form.  With the cut at `x0` (`c = cc x0 + 1`), the pure gas over the slices containing
`x0` is at most the activity of `x0` times the `O2` line gas on the other 2048 sites with end weight `(u, 1, 1)`. -/
theorem pureZat_le_B {uQ : ℚ} {actQ : ZMod 2049 → ℚ} (hu : 0 ≤ uQ) (hu1 : uQ ≤ 1) (hact : ∀ v, 0 ≤ actQ v)
    (nxt : RunStruct)
    (hnxt : ∀ (S : Finset Site) (l : List ℕ), nxt S = some l → S.image cc ≠ Finset.univ ∧
      l.length = (cstarts (S.image cc)).card ∧
      ∀ v ∈ S.image cc, v - 1 ∈ S.image cc ∨ v + 1 ∈ S.image cc)
    (x0 : Site) :
    pureZat (uQ : ℝ) (fun x => (actQ (cc x) : ℝ)) nxt x0 ≤
      ((actQ (cc x0) * (Z3b uQ (fun k => actQ (cc x0 + 1 + (k : ZMod 2049))) (uQ, 1, 1) 2048 0).2.2 : ℚ) : ℝ) := by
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
          _ ≤ actQ (c - 1) * (Z3b uQ (fun k => actQ (c + (k : ZMod 2049))) (uQ, 1, 1) 2048 0).2.2 :=
              sum_cut_le_B hu hu1 hact c F fun P => le_rfl
          _ = _ := by rw [hc1]

/-- `pureZat_le_B` with `nxt = nxtRS`. -/
theorem pureZat_le_RS_B {uQ : ℚ} {actQ : ZMod 2049 → ℚ} (hu : 0 ≤ uQ) (hu1 : uQ ≤ 1) (hact : ∀ v, 0 ≤ actQ v) (x0 : Site) :
    pureZat (uQ : ℝ) (fun x => (actQ (cc x) : ℝ)) nxtRS x0 ≤
      ((actQ (cc x0) * (Z3b uQ (fun k => actQ (cc x0 + 1 + (k : ZMod 2049))) (uQ, 1, 1) 2048 0).2.2 : ℚ) : ℝ) :=
  pureZat_le_B hu hu1 hact nxtRS nxtRS_spec x0

#print axioms sum_cut_le_B
#print axioms pureZat_le_B
#print axioms pureZat_le_RS_B
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
