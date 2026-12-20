import Uniform2754HighSourceOrderedEventOrdSourceLimit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

def complement (w : Nat) := payload-w

def fits (x w : Nat) :=
  safe x (complement w) && (w+(complement w &&& payload) == payload)

theorem stripe_le (x b i : Nat) (hi : i < 13) :
    field (stripe x b) 98 i < 2^49 := by
  rw [stripe_eq _ _ _ hi]
  exact Nat.mod_lt _ (by decide)

theorem fits_le (x w b : Nat) (h : fits (stripe x b) (stripe w b) = true)
    (k : Nat) (hk : k < 13) :
    field (stripe x b) 98 k ≤ field (stripe w b) 98 k := by
  simp only [fits,Bool.and_eq_true] at h
  obtain ⟨hs,he⟩ := h
  have ha := safe_bound hs (fun j hj =>
    Nat.le_trans (Nat.le_of_lt (stripe_le x b j hj)) (by decide)) k hk
  have ht := congrArg (fun z => field z 98 k) (beq_iff_eq.mp he)
  rw [payload_fields ⟨k,hk⟩,field_two] at ht
  · omega
  intro i hi
  have hu : i < 13 := by omega
  have := stripe_le w b i hu
  have := bounded_payload (complement (stripe w b)) i hu
  omega

def dominates (x w : Nat) :=
  fits (stripe x 0) (stripe w 0) && fits (stripe x 1) (stripe w 1)

theorem dominates_le (x w : Nat) (h : dominates x w = true) (j : Nat) (hj : j < 26) :
    field x 49 j ≤ field w 49 j := by
  have hb : fits (stripe x (j%2)) (stripe w (j%2)) = true := by
    simp only [dominates,Bool.and_eq_true] at h
    rcases h with ⟨hl,hr⟩
    rcases show j%2 = 0 ∨ j%2 = 1 by omega with he|he
    · rw [he]; exact hl
    rw [he]; exact hr
  have hk : j/2 < 13 := by omega
  have hh := fits_le _ _ _ hb _ hk
  rwa [stripe_eq _ _ _ hk,stripe_eq _ _ _ hk,Nat.div_add_mod] at hh

#print axioms dominates_le
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
