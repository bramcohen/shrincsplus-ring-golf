import Uniform2754HighSourceOrderedEventSpecialGC
import Uniform2754HighSourceOrderedEventGeo
import Uniform2754HighSourceOrderedEventSpecialLink
import Uniform2754HighSourceOrderedEventSpecialGCT
/-!
The finite table as a supersolution (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

Translation invariance: write `x = path t + delta` (`dl path t x = (zc x - zc (path t)).val`), the root of date `t = a + 1`
is `rt a`, `dl (a+1) (rt a) = epsv (bit a)` with `epsv e = if e then 2048 else 1`; a kid of `x` has
`dl (t+1) (step x b) = (2 dl t x + b + 2049 - bit t) % 2049`.
A natural-number table `tab t delta e` (`e` = the orientation bit `bit (t-1)` of the root of date `t`) with the
integer checks `TabOK` gives the real supersolution `S t x = tab t (dl t x) (bit (t-1)) / D`
needed by `GCs_le` / `conn_spec_le_cg`, with `Gamma t = GamN t / D^4`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def epsv (e : Bool) : ℕ := if e then 2048 else 1

section Tr
variable (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))

/-- Site minus path, as a number below 2049. -/
def dl (t : ℕ) (x : Site) : ℕ := (zc x - zc (path t)).val

theorem dl_lt (t : ℕ) (x : Site) : dl path t x < 2049 := ZMod.val_lt _

theorem val_aff (z : ZMod 2049) (u c : ℕ) (hc : c ≤ 2049) :
    (2 * z + (u : ZMod 2049) - (c : ZMod 2049)).val = (2 * z.val + u + 2049 - c) % 2049 := by
  have h : (2 * z + (u : ZMod 2049) - (c : ZMod 2049)) =
      ((2 * z.val + u + 2049 - c : ℕ) : ZMod 2049) := by
    have h2049 : ((2049 : ℕ) : ZMod 2049) = 0 := ZMod.natCast_self 2049
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [ZMod.natCast_zmod_val]
    push_cast at h2049
    linear_combination -h2049
  rw [h, ZMod.val_natCast]

include hp in
theorem dl_kid (t : ℕ) (x : Site) (b : Bool) :
    dl path (t + 1) (step x b) = (2 * dl path t x + b.toNat + 2049 - (bit t).toNat) % 2049 := by
  have key : zc (step x b) - zc (path (t + 1)) =
      2 * (zc x - zc (path t)) + (b.toNat : ZMod 2049) - ((bit t).toNat : ZMod 2049) := by
    rw [step_zc, hp t, step_zc]
    ring
  unfold dl
  rw [key]
  exact val_aff _ _ _ (by cases bit t <;> simp)

theorem dl_path (t : ℕ) : dl path t (path t) = 0 := by
  unfold dl
  simp

include hp in
theorem dl_rt (a : ℕ) : dl path (a + 1) (rt path bit a) = epsv (bit a) := by
  have h := dl_kid path bit hp a (path a) (!bit a)
  rw [dl_path] at h
  show dl path (a + 1) (step (path a) (!bit a)) = _
  rw [h]
  cases bit a <;> simp [epsv]

theorem dl_sh (t : ℕ) (x : Site) : dl path t (sh x) = (dl path t x + 1024) % 2049 := by
  have key : zc (sh x) - zc (path t) = (zc x - zc (path t)) + (1024 : ZMod 2049) := by
    rw [sh_zc]; ring
  unfold dl
  rw [key]
  have h : ((zc x - zc (path t)) + (1024 : ZMod 2049)) =
      (((zc x - zc (path t)).val + 1024 : ℕ) : ZMod 2049) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.val_natCast]

end Tr

theorem step_ne_bool (x : Site) : step x false ≠ step x true := by
  intro h
  have h1 := congrArg zc h
  rw [step_zc, step_zc] at h1
  have h2 : (1 : ZMod 2049) = 0 := by
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero] at h1
    linear_combination -h1
  exact absurd h2 (by decide)

theorem kids_single (x : Site) : kids {x} = {step x false, step x true} := by
  ext c
  rw [mem_kids]
  simp only [Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro ⟨x', rfl, b, rfl⟩
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨x, rfl, false, rfl⟩
    · exact ⟨x, rfl, true, rfl⟩

theorem prod_kids_single (f : Site → ℚ) (x : Site) :
    ∏ c ∈ kids {x}, f c = f (step x false) * f (step x true) := by
  rw [kids_single, Finset.prod_pair (step_ne_bool x)]

/-- Scaled kid factor: `k = (1 + pp S0)(1 + pp S1) <= kS / D^4`. -/
def kS' (D P : ℕ) (nx : ℕ → Bool → ℕ) (d : ℕ) (c : Bool) : ℕ :=
  (D * D + P * nx ((2 * d + 0 + 2049 - c.toNat) % 2049) c) *
    (D * D + P * nx ((2 * d + 1 + 2049 - c.toNat) % 2049) c)

def kS (D : ℕ) (ppN : ℕ → ℕ) (tab : ℕ → ℕ → Bool → ℕ) (t d : ℕ) (c : Bool) : ℕ :=
  kS' D (ppN t) (tab (t + 1)) d c

structure TabOK (D : ℕ) (tab : ℕ → ℕ → Bool → ℕ) (aN bN ppN GamN : ℕ → ℕ) : Prop where
  hD : 0 < D
  hA : ∀ t, t ≤ 45 → ∀ d, d < 2049 → ∀ e c : Bool, kS D ppN tab t d c ≤ D ^ 3 * (tab t d e + D)
  hB : ∀ t, 1 ≤ t → t ≤ 45 → ∀ e : Bool, D + aN t ≤ tab t (epsv e) e
  hC : ∀ t, 1 ≤ t → t ≤ 45 → ∀ d, d < 2049 → ∀ e c : Bool,
    (d = (epsv e + 1025) % 2049 ∨ d = (epsv e + 1024) % 2049) →
      (D + bN t) * kS D ppN tab t d c ≤ D ^ 4 * tab t d e
  hG : ∀ t, 1 ≤ t → t ≤ 45 → ∀ e c : Bool, kS D ppN tab t (epsv e) c ≤ GamN t
  hG1 : ∀ t, D ^ 4 ≤ GamN t
  hEnd : ∀ t, 45 < t → ∀ d e, tab t d e = 0

theorem one_add_le_aux (p P D n : ℚ) (hD : 0 < D) (hp0 : 0 ≤ p) (hp : p ≤ P / D) (hn : 0 ≤ n) :
    1 + p * (n / D) ≤ (D * D + P * n) / (D * D) := by
  have h1 : p * (n / D) ≤ (P / D) * (n / D) :=
    mul_le_mul_of_nonneg_right hp (by positivity)
  have e : (D * D + P * n) / (D * D) = 1 + (P / D) * (n / D) := by
    field_simp
  rw [e]
  linarith

theorem kid_prod_le (p P D n0 n1 : ℚ) (hD : 0 < D) (hp0 : 0 ≤ p) (hp : p ≤ P / D)
    (h0 : 0 ≤ n0) (h1 : 0 ≤ n1) :
    (1 + p * (n0 / D)) * (1 + p * (n1 / D)) ≤
      ((D * D + P * n0) * (D * D + P * n1)) / D ^ 4 := by
  have a0 := one_add_le_aux p P D n0 hD hp0 hp h0
  have a1 := one_add_le_aux p P D n1 hD hp0 hp h1
  have e : ((D * D + P * n0) * (D * D + P * n1)) / D ^ 4 =
      ((D * D + P * n0) / (D * D)) * ((D * D + P * n1) / (D * D)) := by
    field_simp
  rw [e]
  have hpos0 : 0 ≤ 1 + p * (n0 / D) := by
    have : 0 ≤ p * (n0 / D) := mul_nonneg hp0 (by positivity)
    linarith
  exact mul_le_mul a0 a1 (by
    have : 0 ≤ p * (n1 / D) := mul_nonneg hp0 (by positivity)
    linarith) (le_trans hpos0 a0)

section Main
variable {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site) {a b : ℕ → ℚ}
  (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
  (D : ℕ) (tab : ℕ → ℕ → Bool → ℕ) (aN bN ppN GamN : ℕ → ℕ)
include hr hp

/-- The special side from an integer-checked table: the connected special histories weigh at most
`prod_(s < n) (GamN s / D^4) - 1`, for every `n <= 46`. -/
theorem special_side_table (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hR : ∀ t, pairsOf (roots t) = 0)
    (hr0 : roots 0 = ∅) (hrs : ∀ a, roots (a + 1) ⊆ {rt path bit a})
    (hr46 : ∀ t, 45 < t → roots t = ∅)
    (hT : TabOK D tab aN bN ppN GamN)
    (haN : ∀ t, t ≤ 45 → a t ≤ (aN t : ℚ) / D)
    (hbN : ∀ t, t ≤ 45 → b t ≤ (bN t : ℚ) / D)
    (hpN : ∀ t, t ≤ 45 → pp q r F t ≤ (ppN t : ℚ) / D)
    (n : ℕ) (hn : n ≤ 46) :
    ∑ c ∈ (((Finset.univ : Finset (Fin n → Finset Site)).filter (fun c => Conn c)).filter
        (fun c => SpecH roots 0 n ∅ c)), HW q r F roots a b n 0 ∅ c ≤
      Cg (fun s => (GamN s : ℚ) / (D : ℚ) ^ 4) n 0 - 1 := by
  have hDq : (0 : ℚ) < D := by exact_mod_cast hT.hD
  set S : ℕ → Site → ℚ := fun t x => ((tab t (dl path t x) (bit (t - 1)) : ℕ) : ℚ) / D with hS
  set Γ : ℕ → ℚ := fun s => (GamN s : ℚ) / (D : ℚ) ^ 4 with hΓ
  have hD4 : (0 : ℚ) < (D : ℚ) ^ 4 := by positivity
  have hS0 : ∀ t x, 0 ≤ S t x := fun t x => by positivity
  have hΓ1 : ∀ t, t < 46 → 1 ≤ Γ t := by
    intro t _
    rw [hΓ, le_div_iff₀ hD4, one_mul]
    exact_mod_cast hT.hG1 t
  have hroot1 : ∀ t, (roots t).card ≤ 1 := by
    intro t
    cases t with
    | zero => rw [hr0]; simp
    | succ a' =>
      have := Finset.card_le_card (hrs a')
      rwa [Finset.card_singleton] at this
  have hrootmem : ∀ t x, x ∈ roots t → ∃ a', t = a' + 1 ∧ x = rt path bit a' := by
    intro t x hx
    cases t with
    | zero => rw [hr0] at hx; exact absurd hx (Finset.notMem_empty x)
    | succ a' =>
      exact ⟨a', rfl, Finset.mem_singleton.mp (hrs a' hx)⟩
  -- the kid value of a site
  have hkv : ∀ t x (b' : Bool), S (t + 1) (step x b') =
      ((tab (t + 1) ((2 * dl path t x + b'.toNat + 2049 - (bit t).toNat) % 2049) (bit t) : ℕ) : ℚ) / D := by
    intro t x b'
    show ((tab (t + 1) (dl path (t + 1) (step x b')) (bit (t + 1 - 1)) : ℕ) : ℚ) / D = _
    rw [dl_kid path bit hp t x b', Nat.add_sub_cancel]
  have hkid : ∀ t, t ≤ 45 → ∀ x, ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) ≤
      (kS D ppN tab t (dl path t x) (bit t) : ℚ) / (D : ℚ) ^ 4 := by
    intro t ht x
    rw [prod_kids_single, hkv t x false, hkv t x true]
    have := kid_prod_le (pp q r F t) (ppN t : ℚ) (D : ℚ) (tab (t + 1) ((2 * dl path t x + (false).toNat + 2049 - (bit t).toNat) % 2049) (bit t) : ℚ) (tab (t + 1) ((2 * dl path t x + (true).toNat + 2049 - (bit t).toNat) % 2049) (bit t) : ℚ) hDq (hr.hpp t) (hpN t ht) (by positivity) (by positivity)
    refine le_trans this (le_of_eq ?_)
    unfold kS kS'
    simp only [Bool.toNat_false, Bool.toNat_true]
    push_cast
    ring_nf
  have hkid1 : ∀ t, 46 ≤ t → ∀ x, ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) = 1 := by
    intro t ht x
    rw [prod_kids_single, hkv t x false, hkv t x true, hT.hEnd (t + 1) (by omega),
      hT.hEnd (t + 1) (by omega)]
    simp
  have hk1 : ∀ t x, 1 ≤ ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) := by
    intro t x
    refine one_le_prod_sd _ _ fun c _ => ?_
    have := mul_nonneg (hr.hpp t) (hS0 (t + 1) c)
    linarith
  -- Gamma
  have hGam : ∀ t, t < 46 → ∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) ≤ Γ t := by
    intro t ht
    by_cases hne : roots t = ∅
    · rw [hne, Finset.prod_empty]; exact hΓ1 t ht
    · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨a', rfl, rfl⟩ := hrootmem _ _ hx0
      have hsub : roots (a' + 1) ⊆ {rt path bit a'} := hrs a'
      calc ∏ x ∈ roots (a' + 1), ∏ c ∈ kids {x}, (1 + pp q r F (a' + 1) * S (a' + 1 + 1) c)
          ≤ ∏ x ∈ ({rt path bit a'} : Finset Site),
              ∏ c ∈ kids {x}, (1 + pp q r F (a' + 1) * S (a' + 1 + 1) c) :=
            prod_le_of_subset_sd _ _ hsub _ (fun x _ => hk1 _ x)
        _ = ∏ c ∈ kids {rt path bit a'}, (1 + pp q r F (a' + 1) * S (a' + 1 + 1) c) :=
            Finset.prod_singleton _ _
        _ ≤ (kS D ppN tab (a' + 1) (dl path (a' + 1) (rt path bit a')) (bit (a' + 1)) : ℚ) /
              (D : ℚ) ^ 4 := hkid _ (by omega) _
        _ ≤ Γ (a' + 1) := by
            rw [dl_rt path bit hp a', hΓ]
            have hg := hT.hG (a' + 1) (by omega) (by omega) (bit a') (bit (a' + 1))
            exact div_le_div_of_nonneg_right (by exact_mod_cast hg) hD4.le
  have hHit : ∀ t x, t ≤ 46 → x ∈ roots t → 1 + a t ≤ S t x := by
    intro t x ht hx
    have ht45 : t ≤ 45 := by
      by_contra hc
      have := hr46 t (by omega)
      rw [this] at hx
      exact Finset.notMem_empty _ hx
    obtain ⟨a', rfl, rfl⟩ := hrootmem _ _ hx
    have h1 := hT.hB (a' + 1) (by omega) ht45 (bit a')
    have h2 : S (a' + 1) (rt path bit a') =
        ((tab (a' + 1) (epsv (bit a')) (bit a') : ℕ) : ℚ) / D := by
      show ((tab (a' + 1) (dl path (a' + 1) (rt path bit a')) (bit (a' + 1 - 1)) : ℕ) : ℚ) / D = _
      rw [dl_rt path bit hp a', Nat.add_sub_cancel]
    rw [h2]
    have h3 : (1 : ℚ) + a (a' + 1) ≤ ((D + aN (a' + 1) : ℕ) : ℚ) / D := by
      have := haN (a' + 1) ht45
      push_cast
      rw [add_div, div_self hDq.ne']
      linarith
    refine le_trans h3 (div_le_div_of_nonneg_right ?_ hDq.le)
    exact_mod_cast h1
  have hGen : ∀ t x, t < 46 → x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c)) - 1 ≤ S t x := by
    intro t x ht _ _
    have h1 := hkid t (by omega) x
    have h2 := hT.hA t (by omega) (dl path t x) (dl_lt path t x) (bit (t - 1)) (bit t)
    have h3 : (kS D ppN tab t (dl path t x) (bit t) : ℚ) / (D : ℚ) ^ 4 ≤
        ((tab t (dl path t x) (bit (t - 1)) : ℕ) : ℚ) / D + 1 := by
      rw [div_le_iff₀ hD4]
      have h2' : (kS D ppN tab t (dl path t x) (bit t) : ℚ) ≤
          (D : ℚ) ^ 3 * ((tab t (dl path t x) (bit (t - 1)) : ℕ) + D) := by exact_mod_cast h2
      have : (((tab t (dl path t x) (bit (t - 1)) : ℕ) : ℚ) / D + 1) * (D : ℚ) ^ 4 =
          (D : ℚ) ^ 3 * ((tab t (dl path t x) (bit (t - 1)) : ℕ) + D) := by
        field_simp
      rw [this]
      exact h2'
    show _ ≤ ((tab t (dl path t x) (bit (t - 1)) : ℕ) : ℚ) / D
    linarith
  have hEv : ∀ t x, t < 46 → x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) ≤ S t x := by
    intro t x ht _ hpart
    have hdl : ∃ a', t = a' + 1 ∧ (dl path t x = (epsv (bit a') + 1025) % 2049 ∨
        dl path t x = (epsv (bit a') + 1024) % 2049) := by
      rcases hpart with h | ⟨y, hy, hyx⟩
      · obtain ⟨a', rfl, e⟩ := hrootmem _ _ h
        refine ⟨a', rfl, Or.inl ?_⟩
        have h1 := dl_sh path (a' + 1) x
        rw [e, dl_rt path bit hp a'] at h1
        have h2 := dl_lt path (a' + 1) x
        have h3 : epsv (bit a') = 1 ∨ epsv (bit a') = 2048 := by cases bit a' <;> simp [epsv]
        omega
      · obtain ⟨a', rfl, e⟩ := hrootmem _ _ hy
        refine ⟨a', rfl, Or.inr ?_⟩
        have h1 := dl_sh path (a' + 1) y
        rw [hyx, e, dl_rt path bit hp a'] at h1
        have h3 : epsv (bit a') = 1 ∨ epsv (bit a') = 2048 := by cases bit a' <;> simp [epsv]
        omega
    obtain ⟨a', rfl, hd⟩ := hdl
    have hC := hT.hC (a' + 1) (by omega) (by omega) (dl path (a' + 1) x) (dl_lt path _ x) (bit a') (bit (a' + 1)) hd
    have h1 := hkid (a' + 1) (by omega) x
    have hbN' := hbN (a' + 1) (by omega)
    have hk0 : 0 ≤ ∏ c ∈ kids {x}, (1 + pp q r F (a' + 1) * S (a' + 1 + 1) c) := by
      linarith [hk1 (a' + 1) x]
    have hb0 := hb (a' + 1)
    calc (1 + b (a' + 1)) * ∏ c ∈ kids {x}, (1 + pp q r F (a' + 1) * S (a' + 1 + 1) c)
        ≤ (((D + bN (a' + 1) : ℕ) : ℚ) / D) *
            ((kS D ppN tab (a' + 1) (dl path (a' + 1) x) (bit (a' + 1)) : ℚ) / (D : ℚ) ^ 4) := by
          refine mul_le_mul ?_ h1 hk0 (by positivity)
          push_cast
          rw [add_div, div_self hDq.ne']
          linarith
      _ ≤ ((tab (a' + 1) (dl path (a' + 1) x) (bit a') : ℕ) : ℚ) / D := by
          have hC' : ((D + bN (a' + 1) : ℕ) : ℚ) *
              (kS D ppN tab (a' + 1) (dl path (a' + 1) x) (bit (a' + 1)) : ℚ) ≤
              (D : ℚ) ^ 4 * (tab (a' + 1) (dl path (a' + 1) x) (bit a') : ℚ) := by
            exact_mod_cast hC
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hDq]
          nlinarith [hC', hDq]
      _ = S (a' + 1) x := by
          show _ = ((tab (a' + 1) (dl path (a' + 1) x) (bit (a' + 1 - 1)) : ℕ) : ℚ) / D
          rw [Nat.add_sub_cancel]
  have h1 := conn_spec_le q r F roots a b hr ha hb hR n 0
  have h2 := GCs_leT hr roots S Γ 46 ha hb hroot1 hS0 hΓ1 hGam hHit hEv hGen n 0 ∅ (by omega)
  rw [Finset.prod_empty, mul_one] at h2
  linarith

end Main

#print axioms special_side_table

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
