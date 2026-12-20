import Uniform2754HighSourceOrderedEventOrdWordState
import Uniform2754HighSourceOrderedEventOrdForestDef

/-! Up to date ten the reachable prefix arc contains no pair of
neighbors. Thus through date eleven at most one parent is reachable. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
noncomputable section
local notation "Z" => Forest.Off
variable (w : ℕ → Bool)

def prefixN : ℕ → ℕ
  | 0 => 0
  | t+1 => 2 * prefixN t + (w t).toNat

theorem prefix_lt (t : ℕ) : prefixN w t < 2^t := by
  induction t with
  | zero => simp [prefixN]
  | succ t ih =>
    rw [prefixN,pow_succ]
    cases w t <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

def Reach (t : ℕ) (x : Z) : Prop :=
  ∃ k : ℕ, k < 2^t ∧ (k : Z) = x + (prefixN w t : Z)

theorem reach_zero (t : ℕ) : Reach w t 0 :=
  ⟨_,prefix_lt w t,(zero_add _).symm⟩

theorem reach_kid {t : ℕ} {x : Z} (h : Reach w t x) (b : Bool) :
    Reach w (t+1) (Forest.kidsd w x t b.toNat) := by
  obtain ⟨k,hk,he⟩ := h
  refine ⟨2*k+b.toNat,?_,?_⟩
  · rw [pow_succ]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  · rw [prefixN,Forest.kidsd]
    push_cast
    rw [he]
    ring

theorem reach_root {t : ℕ} (ht : 1 ≤ t) : Reach w t (Forest.eps w t) := by
  obtain _|s := t
  · omega
  have he : Forest.eps w (s+1) = Forest.kidsd w 0 s (!w s).toNat := by
    simp only [Forest.eps,Forest.kidsd,Nat.add_sub_cancel]
    cases w s <;> decide
  rw [he]
  exact reach_kid w (reach_zero w s) _

theorem separate {t : ℕ} (ht : t ≤ 10) {x y : Z} (hx : Reach w t x)
    (hy : Reach w t y) : x + 1024 ≠ y := by
  obtain ⟨k,hk,ek⟩ := hx
  obtain ⟨l,hl,el⟩ := hy
  have hp : 2^t ≤ (1024:ℕ) := Nat.pow_le_pow_right (by decide) ht
  intro h
  have e : ((k+1024:ℕ) : Z) = (l : Z) := by
    push_cast
    rw [ek,el,← h]
    ring
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (show k+1024 < 2049 by omega),
    Nat.mod_eq_of_lt (show l < 2049 by omega)] at e
  omega

theorem exclusive {t : ℕ} (ht : t ≤ 11) (x : Z) :
    ¬ (Reach w (t-1) (Forest.par0 w t x) ∧ Reach w (t-1) (Forest.par1 w t x)) := by
  rintro ⟨h0,h1⟩
  apply separate w (by omega) h0 h1
  unfold Forest.par0 Forest.par1
  rw [sub_mul,one_mul,sub_eq_add_neg,show -(1025:Z) = 1024 by decide]

theorem reach_parent0 (s : ℕ) (x : Z) (h : Reach w s (Forest.par0 w (s+1) x)) :
    Reach w (s+1) x := by
  have h' := reach_kid w h false
  simp only [Forest.kidsd,Forest.par0,Nat.add_sub_cancel,Bool.toNat_false,Nat.cast_zero] at h'
  rw [mul_left_comm,show (2:Z)*1025 = 1 by decide] at h'
  simpa using h'

theorem reach_parent1 (s : ℕ) (x : Z) (h : Reach w s (Forest.par1 w (s+1) x)) :
    Reach w (s+1) x := by
  have h' := reach_kid w h true
  simp only [Forest.kidsd,Forest.par1,Nat.add_sub_cancel,Bool.toNat_true,Nat.cast_one] at h'
  rw [mul_left_comm,show (2:Z)*1025 = 1 by decide] at h'
  simpa using h'

theorem seed_eq {x : Z} (h : Reach w 7 x) (hx : x ≠ 0) (hr : x ≠ Forest.eps w 7) :
    seed (w 5) (w 6) x.val = D := by
  have h0 : x.val ≠ 0 := fun he => hx (ZMod.val_injective 2049 (by simpa using he))
  have h1 : x.val ≠ root (w 6) := by
    have e : (Forest.eps w 7).val = root (w 6) := by
      change (if w 6 = false then (1:Z) else 2048).val = _
      cases w 6 <;> decide
    exact fun he => hr (ZMod.val_injective 2049 (he.trans e.symm))
  obtain ⟨k,hk,he⟩ := h
  have eq : ((k : ℕ) : Z) = ((x.val + prefixN w 7 : ℕ) : Z) := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val,he]
  have hp := prefix_lt w 5
  have hv := ZMod.val_lt x
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (show k < 2049 by omega),
    prefixN,prefixN] at eq
  unfold seed
  simp only [ne_eq, bne_iff_ne,h0,h1,not_false_eq_true,decide_eq_true_eq,
    Bool.and_eq_true,Bool.or_eq_true,true_and]
  split
  · rfl
  · rw [Nat.mod_eq_of_lt (show x.val + (2 * (2 * prefixN w 5 + (w 5).toNat) + (w 6).toNat) < 2049 by omega)] at eq
    omega

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
