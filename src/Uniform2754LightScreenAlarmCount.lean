import RootEarlyDraw

/-! UNTESTED. Finite union bound for at most `q` singleton events under uniform private randomness independent of the guesses.

If `g : Fin q -> A` are `q` guesses fixed before a uniform `s : A`, the set of `s` equal to some guess has at most `q` elements, so its uniform mean is at most `q / |A|`
(`union_singletons`). If the guesses depend on further randomness `w : Omega` drawn independently of `s` (jointly uniform on `Omega x A`), each fibre over `w` has at most `q` hits, so the joint mean is
at most `q / |A|` as well (`union_singletons_indep`). `ev_union_singletons` restates the first as an expected value over `uniform A`. These are generic counting facts: they say nothing about whether any
player path of the actual game has guesses independent of the hidden half of the key; that independence is the premise `g` does not depend on `s`. -/
namespace Short2755.Primary.RootGame.Counter92
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
noncomputable section
open scoped Classical
attribute [local instance 10] Classical.propDecidable
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

/-- UNTESTED. At most `q` singletons: the uniform mean of the hit indicator is at most `q / |A|`. -/
theorem union_singletons {A : Type} [Fintype A] [Nonempty A] (q : ℕ) (g : Fin q → A) :
    umean A (fun s => if ∃ i, g i = s then (1:ℚ) else 0) ≤ (q:ℚ) / (Fintype.card A : ℚ) := by
  unfold umean
  have hp : (0:ℚ) < (Fintype.card A : ℚ) := by exact_mod_cast Fintype.card_pos
  apply div_le_div_of_nonneg_right _ hp.le
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter (fun s : A => ∃ i, g i = s)) ⊆ Finset.univ.image g := by
    intro s hs
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hs).2
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  have c := (Finset.card_le_card h).trans (Finset.card_image_le (s := (Finset.univ : Finset (Fin q))) (f := g))
  rw [Finset.card_univ,Fintype.card_fin] at c
  exact_mod_cast c

/-- UNTESTED. The same bound when the guesses depend on independent randomness `w`. -/
theorem union_singletons_indep {Ω A : Type} [Fintype Ω] [Nonempty Ω] [Fintype A] [Nonempty A] (q : ℕ)
    (g : Ω → Fin q → A) :
    umean (Ω × A) (fun p => if ∃ i, g p.1 i = p.2 then (1:ℚ) else 0) ≤ (q:ℚ) / (Fintype.card A : ℚ) := by
  unfold umean
  have hΩ : (0:ℚ) < (Fintype.card Ω : ℚ) := by exact_mod_cast Fintype.card_pos
  have hA : (0:ℚ) < (Fintype.card A : ℚ) := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  have fibre (w : Ω) : (∑ s : A, if ∃ i, g w i = s then (1:ℚ) else 0) ≤ q := by
    have u := union_singletons q (g w)
    unfold umean at u
    rw [div_le_div_iff_of_pos_right hA] at u
    exact u
  rw [div_le_div_iff₀ (mul_pos hΩ hA) hA]
  calc (∑ w : Ω, ∑ s : A, if ∃ i, g w i = s then (1:ℚ) else 0) * (Fintype.card A : ℚ)
      ≤ (∑ w : Ω, (q:ℚ)) * (Fintype.card A : ℚ) :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun w _ => fibre w) hA.le
    _ = (q:ℚ) * ((Fintype.card Ω : ℚ) * (Fintype.card A : ℚ)) := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

/-- UNTESTED. Expected value form over the uniform draw. -/
theorem ev_union_singletons {A : Type} [Fintype A] [Nonempty A] (q : ℕ) (g : Fin q → A) :
    expectedValue (uniform A) (fun s => ENNReal.ofReal (((if ∃ i, g i = s then (1:ℚ) else 0 : ℚ)) : ℝ)) ≤
      ENNReal.ofReal ((((q:ℚ) / (Fintype.card A : ℚ) : ℚ)) : ℝ) := by
  have h := uniformMean (A := A) (fun s => if ∃ i, g i = s then (1:ℚ) else 0)
    (fun s => by by_cases e : ∃ i, g i = s <;> simp [e])
  refine (le_of_eq h).trans ?_
  exact ENNReal.ofReal_le_ofReal ((Rat.cast_le (K := ℝ)).mpr (union_singletons q g))

#print axioms union_singletons
#print axioms union_singletons_indep
#print axioms ev_union_singletons
end
end Short2755.Primary.RootGame.Counter92
