import Uniform2754HighSourceOrderedEventOrdCertTable
/-!
Certificate tables are antitone in the activities (danieljperry-c1).  Additive, new names.  No `sorry`.  No blanket
Mathlib import.  Imports OrdCertTable.

`CertTable.ok3_of_le` : the site conditions with the same `f, th` hold for smaller activities, so a table built for the
largest activity of each type (the largest background activity, `kappa_t` plus the largest background at a kid) covers
every site of the type.  `cutB_le_table_of_le` : `cutB_le_table` with the line activities only bounded above by the
table (`act (c + j) <= act (ty j)`); the cut site keeps its own activity in the end clause and in front.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### Monotonicity in the activities: a table for the largest activities covers the smaller ones -/

/-- The site conditions are antitone in the activities: with the same `f, th` (all `th >= 0`), smaller nonnegative
activities satisfy them.  So a table built for the largest activity of each type (e.g. the largest background
activity) covers every site of that type. -/
theorem CertTable.ok3_of_le {T : Type} (tb tb' : CertTable T) (u : ℚ) (hu : 0 ≤ u) (hf : tb'.f = tb.f)
    (hth : tb'.th = tb.th) (hth0 : ∀ t, 0 ≤ tb.th t) (ha0 : ∀ t, 0 ≤ tb'.act t) (ha : ∀ t, tb'.act t ≤ tb.act t)
    (t1 t2 t3 : T) (h : tb.ok3 u t1 t2 t3) : tb'.ok3 u t1 t2 t3 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [CertTable.ok3, hf, hth]
  refine ⟨h1, h2, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right (ha t1) (hth0 t2)
    linarith
  · have e1 : u * tb'.act t1 * tb'.act t2 * tb.th t3 ≤ u * tb.act t1 * tb.act t2 * tb.th t3 := by
      have h12 : tb'.act t1 * tb'.act t2 ≤ tb.act t1 * tb.act t2 :=
        mul_le_mul (ha t1) (ha t2) (ha0 t2) (le_trans (ha0 t1) (ha t1))
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 hu) (hth0 t3)
      simpa [mul_assoc] using this
    linarith

/-- `cutB_le_table` with the activities of the line only BOUNDED by the table (the cut site's own activity stays in the
end clause and in front). -/
theorem cutB_le_table_of_le {u : ℚ} {act : ZMod 2049 → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hact : ∀ v, 0 ≤ act v)
    (c : ZMod 2049) {T : Type} (tb : CertTable T) (ty : ℕ → T) (hth0 : ∀ t, 0 ≤ tb.th t)
    (hty : ∀ j : ℕ, j ≤ 2048 → act (c + (j : ZMod 2049)) ≤ tb.act (ty j))
    (h3 : ∀ j : ℕ, j < 2048 → tb.ok3 u (ty j) (ty (j + 1)) (ty (j + 2)))
    (hend : 1 ≤ tb.f (ty 2048) ∧ 1 ≤ tb.th (ty 2048) ∧ 1 ≤ tb.th (ty 2049) ∧
      tb.f (ty 2048) ≤ act (c - 1) * tb.th (ty 2049)) :
    cutB u act c ≤ (1 + act (c - 1) * tb.th (ty 0)) * Pf (fun j => tb.f (ty j)) 2048 0 := by
  -- the table with the actual activities of the line
  let tb' : CertTable ℕ := ⟨fun j => act (c + (j : ZMod 2049)), fun j => tb.f (ty j), fun j => tb.th (ty j)⟩
  have hc : act (c + ((2048 : ℕ) : ZMod 2049)) = act (c - 1) := by rw [last_eq]
  have h3' : ∀ j : ℕ, j < 2048 → tb'.ok3 u j (j + 1) (j + 2) := by
    intro j hj
    have hok := h3 j hj
    obtain ⟨h1, h2, hO, hE⟩ := hok
    refine ⟨h1, h2, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right (hty j (by omega)) (hth0 (ty (j + 1)))
      show 1 + act (c + (j : ZMod 2049)) * tb.th (ty (j + 1)) ≤ tb.th (ty j) * tb.f (ty j)
      linarith
    · show tb.f (ty (j + 1)) + u * act (c + (j : ZMod 2049)) * act (c + ((j + 1 : ℕ) : ZMod 2049)) * tb.th (ty (j + 2)) ≤
        tb.f (ty j) * tb.f (ty (j + 1))
      have h12 : act (c + (j : ZMod 2049)) * act (c + ((j + 1 : ℕ) : ZMod 2049)) ≤ tb.act (ty j) * tb.act (ty (j + 1)) :=
        mul_le_mul (hty j (by omega)) (hty (j + 1) (by omega)) (hact _) (le_trans (hact _) (hty j (by omega)))
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 hu) (hth0 (ty (j + 2)))
      have e : u * (act (c + (j : ZMod 2049)) * act (c + ((j + 1 : ℕ) : ZMod 2049))) * tb.th (ty (j + 2)) =
          u * act (c + (j : ZMod 2049)) * act (c + ((j + 1 : ℕ) : ZMod 2049)) * tb.th (ty (j + 2)) := by ring
      have e' : u * (tb.act (ty j) * tb.act (ty (j + 1))) * tb.th (ty (j + 2)) =
          u * tb.act (ty j) * tb.act (ty (j + 1)) * tb.th (ty (j + 2)) := by ring
      linarith
  have hend' : tb'.okEnd 2048 2049 := by
    refine ⟨hend.1, hend.2.1, hend.2.2.1, ?_⟩
    show tb.f (ty 2048) ≤ act (c + ((2048 : ℕ) : ZMod 2049)) * tb.th (ty 2049)
    rw [hc]
    exact hend.2.2.2
  have := cutB_le_table hu hu1 hact c tb' id (fun j _ => rfl) h3' hend'
  simpa using this

#print axioms CertTable.ok3_of_le
#print axioms cutB_le_table_of_le

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
