import Uniform2754HighSourceOrderedEventOrdAvail
/-!
Step 2 geometry of Dan's statement (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.

* `avIvl_no_antipodal` : an interval of `m <= 1024` consecutive sites contains no antipodal pair (`c` and `sh c`);
* `run_kids_no_antipodal` : the kids of ONE run (two antipodal intervals of `l <= 511` sites) contain no antipodal pair
  (kids of a run lie in one interval of `2 l + 1` sites, `avRun_kids`);
* `antipodal_parent_offsets` : if `step p' b' = sh (step p b)` (two kids that are antipodal), the parents differ by 512 (same kid bit),
  1537 (`b = true`, `b' = false`) or 1536 (`b = false`, `b' = true`), as site values mod 2049.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem avIvl_no_antipodal {x : Site} {m : ℕ} (hm : m ≤ 1024) {c : Site} (hc : c ∈ avIvl x m) :
    sh c ∉ avIvl x m := by
  intro hs
  obtain ⟨i, hi, hv⟩ := mem_avIvl.1 hc
  obtain ⟨j, hj, hw⟩ := mem_avIvl.1 hs
  have hsv : (sh c).val = (c.val + 1024) % 2049 := rfl
  have hx := x.isLt
  have hcc := c.isLt
  omega

theorem run_kids_no_antipodal {x : Site} {l : ℕ} (hl : l ≤ 511) {c : Site}
    (hc : c ∈ kids (avIvl x l ∪ avIvl (sh x) l)) : sh c ∉ kids (avIvl x l ∪ avIvl (sh x) l) := by
  intro hs
  have h1 := avRun_kids x l hc
  have h2 := avRun_kids x l hs
  exact avIvl_no_antipodal (by omega) h1 h2

/-- Back from `ZMod 2049` to a residue: `y = x + c` in `ZMod 2049` with `y < 2049` gives `y = (x + c) % 2049`. -/
theorem zmod_to_nat {x y c : ℕ} (hy : y < 2049) (h : (y : ZMod 2049) = (x : ZMod 2049) + (c : ZMod 2049)) :
    y = (x + c) % 2049 := by
  have h1 : ((y : ℕ) : ZMod 2049) = ((x + c : ℕ) : ZMod 2049) := by
    push_cast
    exact h
  have h2 := (ZMod.natCast_eq_natCast_iff' y (x + c) 2049).1 h1
  rw [Nat.mod_eq_of_lt hy] at h2
  exact h2

/-- Nat core, through `ZMod 2049` (`2 * 1025 = 1` there): the three offsets of two antipodal kids' parents. -/
theorem anti_nat (x y e e' : ℕ) (hy : y < 2049) (he : e ≤ 1) (he' : e' ≤ 1)
    (h : (2 * y + e') % 2049 = ((2 * x + e) % 2049 + 1024) % 2049) :
    (e = e' ∧ y = (x + 512) % 2049) ∨ (e = 1 ∧ e' = 0 ∧ y = (x + 1537) % 2049) ∨
      (e = 0 ∧ e' = 1 ∧ y = (x + 1536) % 2049) := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  have h1 := congrArg (Nat.cast : ℕ → ZMod 2049) h
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1
  have h2 : (y : ZMod 2049) = x + 512 + 1025 * ((e : ZMod 2049) - e') := by
    linear_combination (1025 : ZMod 2049) * h1 + ((x : ZMod 2049) - y + 512) * h0
  interval_cases e <;> interval_cases e'
  · left
    refine ⟨rfl, zmod_to_nat hy (c := 512) ?_⟩
    push_cast at h2 ⊢
    linear_combination h2
  · right; right
    refine ⟨rfl, rfl, zmod_to_nat hy (c := 1536) ?_⟩
    push_cast at h2 ⊢
    linear_combination h2 - h0
  · right; left
    refine ⟨rfl, rfl, zmod_to_nat hy (c := 1537) ?_⟩
    push_cast at h2 ⊢
    linear_combination h2
  · left
    refine ⟨rfl, zmod_to_nat hy (c := 512) ?_⟩
    push_cast at h2 ⊢
    linear_combination h2

theorem antipodal_parent_offsets (p p' : Site) (b b' : Bool) (h : step p' b' = sh (step p b)) :
    (b = b' ∧ p'.val = (p.val + 512) % 2049) ∨ (b = true ∧ b' = false ∧ p'.val = (p.val + 1537) % 2049) ∨
      (b = false ∧ b' = true ∧ p'.val = (p.val + 1536) % 2049) := by
  have hv := congrArg Fin.val h
  have e1 : (step p' b').val = (2 * p'.val + b'.toNat) % 2049 := rfl
  have e2 : (sh (step p b)).val = ((2 * p.val + b.toNat) % 2049 + 1024) % 2049 := rfl
  rw [e1, e2] at hv
  have key := anti_nat p.val p'.val b.toNat b'.toNat p'.isLt (Bool.toNat_le b) (Bool.toNat_le b') hv
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left
    exact ⟨by cases b <;> cases b' <;> simp_all, h2⟩
  · right; left
    exact ⟨by cases b <;> simp_all, by cases b' <;> simp_all, h3⟩
  · right; right
    exact ⟨by cases b <;> simp_all, by cases b' <;> simp_all, h3⟩

#print axioms run_kids_no_antipodal
#print axioms antipodal_parent_offsets
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
