import Uniform2754HighSourceOrderedEventOrdCorePath

/-! GC reads the root set in its terminal clause. The cardinality
hypothesis in the cap rows forces this set to be empty at date 46.
The zero-start reduction below preserves every one of the first
45 bits and allows an arbitrary extension thereafter. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open Finset ForestMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {path : ℕ → Site} {bits : ℕ → Bool} {roots : ℕ → Finset Site}

theorem cap_roots_end (hcc : ∀ t, (roots t).card ≤ ccf t)
    {t : ℕ} (ht : 46 ≤ t) : roots t = ∅ := by
  have h := hcc t
  rw [ccf,if_neg (by omega)] at h
  exact card_eq_zero.mp (Nat.eq_zero_of_le_zero h)

theorem cap_roots_sub (hrr : ∀ a, roots (a+1) ⊆ {rt path bits a})
    (hcc : ∀ t, (roots t).card ≤ ccf t) (t : ℕ) :
    roots t ⊆ fullRoots path bits t := by
  unfold fullRoots
  split
  · rename_i ht
    simpa only [Nat.sub_add_cancel ht.1] using hrr (t-1)
  · rename_i ht
    have h := hcc t
    rw [ccf,if_neg ht] at h
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h)]

def originPath (w : ℕ → Bool) : ℕ → Site
  | 0 => ⟨0,by decide⟩
  | t+1 => step (originPath w t) (w t)

theorem origin_step (w : ℕ → Bool) (t : ℕ) :
    originPath w (t+1) = step (originPath w t) (w t) := by rw [originPath]

theorem roots_prefix {w : ℕ → Bool} (he : ∀ i < 45, bits i = w i) :
    fullRoots (originPath bits) bits = fullRoots (originPath w) w := by
  have hp (t : ℕ) (ht : t ≤ 45) : originPath bits t = originPath w t := by
    induction t with
    | zero => simp [originPath]
    | succ t ih => rw [origin_step,origin_step,ih (by omega),he t (by omega)]
  funext t
  unfold fullRoots
  split
  · rename_i ht
    rw [rt,rt,hp (t-1) (by omega),he (t-1) (by omega)]
  · rfl

theorem core_prefix {q : ℚ} {r F a b : ℕ → ℚ}
    (hr : RatesOK q r F) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hp : ∀ t, path (t+1) = step (path t) (bits t))
    (hrr : ∀ t, roots (t+1) ⊆ {rt path bits t}) (hcc : ∀ t, (roots t).card ≤ ccf t)
    {n : ℕ} (hn : n ≤ 46) {w : ℕ → Bool} (he : ∀ i < 45, bits i = w i) :
    GC q r F roots a b n 0 ∅ ≤
      GC q r F (fullRoots (originPath w) w) a b 46 0 ∅ := by
  apply (core_horizon hr ha hb (cap_roots_sub hrr hcc) hn 0 ∅).trans
  rw [core_path path (originPath bits) bits hp (origin_step bits),roots_prefix he]

#print axioms cap_roots_end
#print axioms core_prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
