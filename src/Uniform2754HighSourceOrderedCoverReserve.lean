import Uniform2754HighSourceOrderedCover
/-!
The cover as a single reserve (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.

`coverBounds_reserve` : a nonnegative law `T` on `RE` supported on the dummy end status `x`, of total mass at most 1, whose mass on "some day resolved" (`r ≠ ∅`) is at most `κ`, is dominated by
`coverRE (reserveC κ)` where `reserveC κ` puts mass `1` on the empty resolution vector and `κ` on the full one.  Pure union-bound: no association between the days is needed.
The pool's `κ` is then `∑_d (pool size) * 2 * rateWide k (t0 + d)` (`aliasWide`, `probUnion`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

/-- The reserve cover: nothing resolved with mass 1, everything resolved with mass `κ`. -/
def reserveC (κ : ℚ) : Res → ℚ := fun r =>
  if r = (fun _ => true) then κ else if r = (fun _ => false) then 1 else 0

theorem false_ne_true : (fun _ : Fin 4 => false) ≠ (fun _ : Fin 4 => true) := by
  intro h
  have := congrFun h 0
  simp at this

theorem coverBounds_reserve (κ : ℚ) (hκ : 0 ≤ κ) (T : RE → ℚ) (hT0 : ∀ x, 0 ≤ T x)
    (hsupp : ∀ x : RE, x.e ≠ St.x → T x = 0) (htot : ∑ x, T x ≤ 1)
    (hany : ∑ x ∈ univ.filter (fun x : RE => x.r ≠ (fun _ => false)), T x ≤ κ) :
    CoverBounds (reserveC κ) T := by
  have hCn : ∀ r, 0 ≤ reserveC κ r := by
    intro r
    unfold reserveC
    split_ifs <;> first | exact hκ | norm_num
  refine ⟨?_, hT0⟩
  intro U hU
  have hRn : ∀ x, 0 ≤ coverRE (reserveC κ) x := coverRE_nonneg _ hCn
  let bot : RE := ⟨fun _ => false, St.x⟩
  let top : RE := ⟨fun _ => true, St.x⟩
  have hbt : bot ≠ top := by
    intro h
    have := congrArg (fun z : RE => z.r 0) h
    simp [bot, top] at this
  have hcb : coverRE (reserveC κ) bot = 1 := by
    simp [coverRE, reserveC, bot, false_ne_true]
  have hct : coverRE (reserveC κ) top = κ := by
    simp [coverRE, reserveC, top]
  by_cases hA : bot ∈ U
  · have hB : top ∈ U := hU _ hA _ ⟨fun d => Bool.false_le _, rfl⟩
    calc ∑ x ∈ U, T x ≤ ∑ x, T x :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hT0 x)
      _ ≤ 1 := htot
      _ ≤ ∑ x ∈ ({bot, top} : Finset RE), coverRE (reserveC κ) x := by
          rw [Finset.sum_pair hbt, hcb, hct]
          linarith
      _ ≤ ∑ x ∈ U, coverRE (reserveC κ) x :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption)
            (fun x _ _ => hRn x)
  · by_cases hex : ∃ r : Res, (⟨r, St.x⟩ : RE) ∈ U
    · obtain ⟨r, hr⟩ := hex
      have hB : top ∈ U := hU _ hr _ ⟨fun d => Bool.le_true _, rfl⟩
      have hp : ∀ x ∈ U, T x ≤ if x.r ≠ (fun _ => false) then T x else 0 := by
        intro x hx
        by_cases hr0 : x.r = (fun _ => false)
        · rw [if_neg (not_not.mpr hr0)]
          by_cases he : x.e = St.x
          · exfalso
            obtain ⟨r', e'⟩ := x
            simp only at hr0 he
            subst hr0
            subst he
            exact hA hx
          · rw [hsupp x he]
        · rw [if_pos hr0]
      have h1 : ∑ x ∈ U, T x ≤ κ := by
        calc ∑ x ∈ U, T x ≤ ∑ x ∈ U, (if x.r ≠ (fun _ => false) then T x else 0) :=
              Finset.sum_le_sum hp
          _ ≤ ∑ x, (if x.r ≠ (fun _ => false) then T x else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
                (fun x _ _ => by split_ifs <;> first | exact hT0 x | exact le_rfl)
          _ = ∑ x ∈ univ.filter (fun x : RE => x.r ≠ (fun _ => false)), T x := by
              rw [Finset.sum_filter]
          _ ≤ κ := hany
      calc ∑ x ∈ U, T x ≤ κ := h1
        _ = coverRE (reserveC κ) top := hct.symm
        _ ≤ ∑ x ∈ U, coverRE (reserveC κ) x :=
            Finset.single_le_sum (f := coverRE (reserveC κ)) (fun x _ => hRn x) hB
    · have h0 : ∑ x ∈ U, T x = 0 := by
        refine Finset.sum_eq_zero fun x hx => hsupp x ?_
        intro he
        apply hex
        refine ⟨x.r, ?_⟩
        obtain ⟨r', e'⟩ := x
        simp only at he
        subst he
        exact hx
      rw [h0]
      exact Finset.sum_nonneg fun x _ => hRn x

#print axioms coverBounds_reserve
end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
