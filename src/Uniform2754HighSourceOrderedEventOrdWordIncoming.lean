import Uniform2754HighSourceOrderedEventOrdWordSupport

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
noncomputable section
local notation "Z" => Forest.Off
variable (w : ℕ → Bool) (p : Forest.FPar)

theorem absent {t : ℕ} (ht : 1 ≤ t) {x : Z} (h : ¬ Reach w t x) : total w p t x = 0 := by
  by_contra he
  exact h (total_reach w p ht x he)

theorem source_formula (s : ℕ) (x : Z) :
    Forest.d1 w (s+1) x = scaled (src (w (s-1)) (w s) x.val) := by
  simp only [Forest.d1,src,root_iff,par0_val,par1_val,beq_iff_eq,Nat.add_sub_cancel]
  have hd := dpos
  split_ifs <;> simp [scaled,add_div,ne_of_gt hd]

theorem zero_in {s : ℕ} (hs : 1 ≤ s) (hu : s+1 ≤ 11) (x : Z)
    (h : (x.val == 0 || src (w (s-1)) (w s) x.val != 0) = true) :
    arriving w p (s+1) x = 0 := by
  have ex := exclusive w hu x
  rw [Nat.add_sub_cancel] at ex
  have zero : ∀ y : Z, y = 0 ∨ y = Forest.eps w s → Reach w s y ∧ total w p s y = 0 := by
    intro y hy
    rcases hy with rfl|rfl
    · exact ⟨reach_zero w s,path_empty w p hs (by omega)⟩
    · exact ⟨reach_root w hs,root_empty w p hs⟩
  have either : (Forest.par0 w (s+1) x = 0 ∨ Forest.par0 w (s+1) x = Forest.eps w s) ∨
      (Forest.par1 w (s+1) x = 0 ∨ Forest.par1 w (s+1) x = Forest.eps w s) := by
    rw [Bool.or_eq_true] at h
    rcases h with hz|hr
    · have hx : x = 0 := ZMod.val_injective 2049 (by simpa using hz)
      subst x
      cases he : w s
      · exact Or.inl (Or.inl (by simp [Forest.par0,he]))
      · exact Or.inr (Or.inl (by simp [Forest.par1,he]))
    · simp only [root_iff,par0_val,par1_val,Nat.add_sub_cancel]
      simp only [src,bne_iff_ne,beq_iff_eq] at hr
      split_ifs at hr <;> omega
  rw [arriving,Nat.add_sub_cancel]
  rcases either with h0|h1
  · obtain ⟨hy,hz⟩ := zero _ h0
    rw [hz,absent w p hs (fun h => ex ⟨hy,h⟩),zero_add]
  · obtain ⟨hy,hz⟩ := zero _ h1
    rw [hz,absent w p hs (fun h => ex ⟨h,hy⟩),zero_add]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
