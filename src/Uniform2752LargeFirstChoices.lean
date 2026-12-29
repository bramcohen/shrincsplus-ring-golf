import Uniform2752InteriorBandSmallPhysical
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
variable {X : Type}

/-- Ordered distinct markers, with a continuation for the rest of the record. -/
def choices (w : X → ℕ) : ℕ → ℕ → Finset X → (List X → ℚ) → ℚ
  | 0, _, _, pay => pay []
  | n+1, c, s, pay => ∑ x ∈ s, (w x : ℚ) / c *
      choices w n (c-8) (@Finset.erase X (Classical.typeDecidableEq X) s x) (fun xs => pay (x :: xs))

theorem choices_cover (w : X → ℕ) (n c : ℕ) (s : Finset X) (pay : List X → ℚ)
    (fit : n = 0 ∨ 8*(n-1) < c) (mass : c ≤ ∑ x ∈ s, w x)
    (small : ∀ x ∈ s, w x ≤ 8)
    (covers : ∀ xs, xs.length = n → xs.Nodup → (∀ x ∈ xs, x ∈ s) → 1 ≤ pay xs) :
    1 ≤ choices w n c s pay := by
  letI : DecidableEq X := Classical.typeDecidableEq X
  induction n generalizing c s pay with
  | zero => exact covers [] rfl (by simp) (by simp)
  | succ n ih =>
    have hc : 0 < (c : ℚ) := by
      have : 0 < c := by omega
      exact_mod_cast this
    rw [choices]
    calc
      (1 : ℚ) ≤ (∑ x ∈ s, (w x : ℚ)) / c := by
        rw [le_div_iff₀ hc, one_mul]
        exact_mod_cast mass
      _ ≤ _ := by
        rw [Finset.sum_div]
        refine sum_le_sum fun x hx => le_mul_of_one_le_right (by positivity) ?_
        refine ih _ _ _ (by omega) ?_ (fun y hy => small y (mem_of_mem_erase hy)) ?_
        · rw [← sum_erase_add _ _ hx] at mass
          have := small x hx
          omega
        · intro xs len nd sub
          apply covers
          · simp [len]
          · exact List.nodup_cons.mpr ⟨fun h => notMem_erase _ _ (sub x h), nd⟩
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | h
            · exact hx
            · exact mem_of_mem_erase (sub y h)

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Large Reentry.LargePort.FirstCover

/-- The blocked-cell demand pays for continuations on ordered distinct
markers. The continuation may depend on the entire chosen list. -/
theorem occupied_choices {H : Type} {p : Tapes H} {f : FrameOf} {t : ℕ} {S : Finset Arc}
    (eq : covered S = covered (pool f p t)) (k c : ℕ)
    (budget : c ≤ ((gaps S).filter fun z => f.blocked p t 9 z).card - 4 * eta (gaps S))
    (legal : k = 0 ∨ 8*(k-1) < c) (pay : List Marker → ℚ)
    (covers : ∀ xs, xs.length = k → xs.Nodup → (∀ x ∈ xs, x ∈ occupied f p t) → 1 ≤ pay xs) :
    1 ≤ choices (fun x => (part (gaps S) x).card) k c (occupied f p t) pay := by
  apply choices_cover _ _ _ _ _ legal _ _ covers
  · have h := lower (aligned S) (occupied f p t) (filter_subset (fun z => f.blocked p t 9 z) (gaps S))
      (fun _ hz => hit eq (mem_filter.mp hz).1 (mem_filter.mp hz).2)
    unfold weight at h
    rw [← Nat.cast_sum] at h
    exact budget.trans (Nat.cast_le.mp h)
  · intro x _
    have h := weight_cap (gaps S) x
    unfold weight at h
    exact_mod_cast h

#print axioms occupied_choices
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
end
