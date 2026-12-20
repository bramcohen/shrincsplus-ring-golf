import Uniform2754HighSourceOrderedEventOrdForestBack
import Uniform2754HighSourceOrderedEventOrdForestMatch

/-! Bound root factors before date eight by following their two child
subtrees until the packed table applies. Check every intermediate vertex
is ordinary before using the child product as an upper bound. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open ForestMass
noncomputable section
set_option maxHeartbeats 1600000

variable (h : Bool)
local notation "b" => Rows.bits (rows h)
local notation "Z" => Forest.Off

def early : ℕ → ℕ → ℕ → ℕ
  | 0, t, i => (rows h).K t i
  | n+1, t, i =>
    (early n (t+1) ((rows h).child t i 0) * early n (t+1) ((rows h).child t i 1)
      + D^4 - 1) / D^4

def safe : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, t, i =>
    let ok := fun j =>
      let y := (rows h).child t i j
      y != (rows h).root (t+1) && !(rows h).side (t+1) y && safe n (t+1) y
    ok 0 && ok 1

private theorem checked (hill : Bool) :
    allBelow (fun s =>
      let i := (rows hill).root (s+1)
      let n := 7-(s+1)
      safe hill n (s+1) i && early hill n (s+1) i * 2000 ≤ 2001*D^4) 45 = true := by
  cases hill <;> decide +kernel

local notation "S" => Forest.SS param b
local notation "K" => Forest.KK param b

private theorem product_bound {x y : ℝ} {u v : ℕ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ u/(D:ℝ)^4) (hy : y ≤ v/(D:ℝ)^4) :
    x*y ≤ (((u*v+D^4-1)/D^4 : ℕ) : ℝ)/(D:ℝ)^4 := by
  have hd := dpos
  have hc := le_ceil_div (u*v) (D^4) (by decide)
  have hr : (u:ℝ)*v ≤ (D:ℝ)^4 * (((u*v+D^4-1)/D^4 : ℕ) : ℝ) := by exact_mod_cast hc
  refine (mul_le_mul hx hy hy0 (hx0.trans hx)).trans ?_
  field_simp
  linarith

private theorem early_bound (n t : ℕ) (ht : 1 ≤ t) (hu : t+n ≤ 45) (hl : 7 ≤ t+n)
    (x : Z) (hc : safe h n t x.val = true) :
    K t x ≤ (early h n t x.val : ℝ) / (D:ℝ)^4 := by
  induction n generalizing t x with
  | zero =>
    have hp := (rates (t:=t) (by omega)).1
    have h0 (j : ℕ) : 0 ≤ 1 + Forest.pp param t * S (t+1) (Forest.kidsd b x t j) :=
      add_nonneg zero_le_one (mul_nonneg hp.1 (SS_nonneg h (by omega) (by omega) _))
    have hle (j : ℕ) : 1 + Forest.pp param t * S (t+1) (Forest.kidsd b x t j) ≤
        1 + scaled ((rows h).pp t) * scaled ((rows h).S (t+1) ((rows h).child t x.val j)) := by
      rw [pp_r, ← child_val]
      exact add_le_add_right (mul_le_mul hp.2.2 (SS_le h (by omega) (by omega) _)
        (SS_nonneg h (by omega) (by omega) _) (sc0 _)) _
    refine (mul_le_mul (hle 0) (hle 1) (h0 1) ((h0 0).trans (hle 0))).trans ?_
    rw [early]
    unfold Rows.K scaled
    push_cast
    have hd := dpos
    apply le_of_eq
    field_simp
  | succ n ih =>
    have hp := (rates (t:=t) (by omega)).1
    have aux (j : ℕ) (hj : j = 0 ∨ j = 1) :
        let y := Forest.kidsd b x t j
        0 ≤ 1+Forest.pp param t*S (t+1) y ∧
        1+Forest.pp param t*S (t+1) y ≤ (early h n (t+1) ((rows h).child t x.val j) : ℝ)/(D:ℝ)^4 := by
      intro y
      have hy : y.val = (rows h).child t x.val j := child_val h t x j
      have hh : (y.val ≠ (rows h).root (t+1) ∧ (rows h).side (t+1) y.val = false) ∧
          safe h n (t+1) y.val = true := by
        rw [hy]
        simp only [safe,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at hc
        rcases hj with rfl|rfl
        · exact hc.1
        · exact hc.2
      have hs := SS_nonneg h (by omega) (by omega : t+1 ≤ 46) y
      refine ⟨add_nonneg zero_le_one (mul_nonneg hp.1 hs),?_⟩
      rw [← hy]
      refine le_trans ?_ (ih (t+1) (by omega) (by omega) (by omega) y hh.2)
      refine (add_le_add_right (mul_le_of_le_one_left hs hp.2.1) 1).trans ?_
      rw [SS_step h (by omega) (by omega),if_neg hh.1.1,hh.1.2]
      simp
    rw [early]
    exact product_bound (aux 0 (.inl rfl)).1 (aux 1 (.inr rfl)).1
      (aux 0 (.inl rfl)).2 (aux 1 (.inr rfl)).2

theorem root_K {t : ℕ} (ht : 1 ≤ t) (hu : t ≤ 45) :
    K t (Forest.eps b t) ≤ 2001/2000 := by
  obtain _|s := t
  · omega
  have hc := allBelow_spec (checked h) s (by omega)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  have v := early_bound h (7-(s+1)) (s+1) ht (by omega) (by omega) (Forest.eps b (s+1))
    (by rw [root_val]; exact hc.1)
  rw [root_val] at v
  apply v.trans
  have hd := dpos
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast hc.2

#print axioms root_K
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
