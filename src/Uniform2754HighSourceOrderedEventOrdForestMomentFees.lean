import Uniform2754HighSourceOrderedEventOrdForestMomentBridge

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input
open Finset
noncomputable section
local notation "C" => ZMod 2049

def standard (a : Input) : Bool := decide (
  0 < a.q ∧ 1 ≤ a.rate ∧ a.rate ≤ a.extra ∧ 0 < a.k ∧ 0 ≤ a.bg ∧
  a.forced false false ≤ a.forced false true ∧
  0 < a.eta ∧ a.eta ≤ 1 ∧ a.k ≤ a.L ∧ 0 ≤ a.quiet ∧ 0 ≤ a.low ∧
  0 < a.disc ∧ a.disc ≤ 1)

variable (a : Input) (fb : Bool) (z : C → Cell)

theorem rates (h : a.standard = true) : (a.table fb z).Rates := by
  unfold standard at h
  obtain ⟨hq,hr,he,hk,hb,hf,_⟩ := of_decide_eq_true h
  exact ⟨hq,hr,he,zero_lt_one,le_rfl,hk,hb,hf⟩

theorem discount (h : a.standard = true) : 0 < a.disc ∧ a.disc ≤ 1 := by
  unfold standard at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hd⟩ := of_decide_eq_true h
  exact hd

def mult (root paid : Bool) : ℚ := if paid then a.small root else a.big root

def total (l r : Bool) : ℚ := a.mult true l * a.mult false r *
  up (a.q^2049)

def pricesFor (l r : Bool) : Prices := ⟨a.eta,a.k/a.L,a.total l r⟩

theorem correction (l r : Bool)
    (hp : (∏ i, (z i).boost) = a.mult true l * a.mult false r)
    (hg : ∀ i, 0 < (z i).boost) :
    (∏ i, (z i).boost) * a.q^2049 ≤ (a.pricesFor l r).M := by
  change _ ≤ a.total l r
  unfold total
  rw [← hp]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => (hg i).le)
  generalize a.q^2049 = x
  unfold up
  have hd : (0:ℤ) < x.den := by exact_mod_cast x.den_pos
  have h : x.num * 1000000000000 ≤
      ((x.num * 1000000000000 + x.den - 1) / x.den) * (x.den : ℤ) := by
    have hmod := Int.emod_lt_of_pos (x.num*1000000000000 + x.den - 1) hd
    have hid := Int.emod_add_mul_ediv (x.num*1000000000000 + x.den - 1) x.den
    rw [mul_comm _ (x.den : ℤ)]
    omega
  conv_lhs => rw [← Rat.num_div_den x]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast h

theorem valid_prices {l r : Bool} (h : a.standard = true)
    (hp : (∏ i, (z i).boost) = a.mult true l * a.mult false r)
    (hg : ∀ i, 0 < (z i).boost)
    {s : Cert} (hk : s.kap = a.k) (hr : s.rate = a.rate)
    (hq : quietFee s = a.quiet) (hlam : s.lam = a.L) (hb : busyFee s = a.xi*a.low) :
    Valid s (a.pricesFor l r) := by
  unfold standard at h
  obtain ⟨hpos,_,_,hk0,_,_,he,he1,hk1,hq0,hl,_⟩ := of_decide_eq_true h
  have hl0 := lt_of_lt_of_le zero_lt_one a.ranges.2.2.2.2.1
  refine ⟨he,he1,div_pos hk0 hl0,?_,?_,?_,?_,hq0.trans hq.ge,?_⟩
  · exact (div_le_one hl0).mpr hk1
  · rw [hr,hk]; exact le_rfl
  · rw [hr,hlam]; change a.eta * a.k ≤ a.eta * (a.k / a.L * a.L)
    rw [div_mul_cancel₀ _ hl0.ne']
  · exact (mul_nonneg (prod_nonneg fun i _ => (hg i).le)
      (pow_nonneg hpos.le _)).trans (a.correction z l r hp hg)
  · rw [hb]; exact mul_nonneg (zero_le_one.trans a.ranges.2.2.1) hl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input
open Finset
noncomputable section
local notation "C" => ZMod 2049
set_option maxHeartbeats 1000000

variable (a : Input)

theorem factor (l r : Bool) :
    a.price l r = a.total l r * a.extra^2 * (a.k/a.L) := rfl

theorem arc_fee (b : Arc.Model) (hd : b.d = a.disc)
    (f y : ℚ) (t u j : ℕ) :
    Arc.fee b (a.pricesFor false false) f y t u j =
      f * (a.total false false * a.disc^j * y^2 * a.eta^t * (a.k/a.L)^u) := by
  simp only [Arc.fee,Bill,pricesFor,Arc.reduced,hd,pow_zero,mul_one]

theorem missPrice {b : Arc.Model} (hm : a.met = false) (h : a.passes = true)
    (hd : b.d = a.disc) (hr : b.s.root = a.extra) (ht : b.s.rate = a.rate)
    (h0 : 0 < a.extra)
    (hq : quietFee (Arc.refCert b) = a.quiet)
    (hb : busyFee (Arc.refCert b) = a.xi * a.low)
    (hx : maxFee (Arc.refCert b) = a.xi * max a.low a.high)
    {t : C} (hg : ¬ a.busy → t+1023 ∉ b.s.bad ∧ t+1024 ∉ b.s.bad ∧
      t+1025 ∉ b.s.bad ∧ t+1026 ∉ b.s.bad) :
    if a.busy then Arc.Busy b (a.pricesFor false false)
    else Arc.Quiet b (a.pricesFor false false) t := by
  simp only [passes,hm,Bool.false_eq_true,if_false,Bool.and_eq_true,
    factor] at h
  have huge : Arc.fee b (a.pricesFor false false) (maxFee (Arc.refCert b)) b.s.root 1800 1 0 ≤ 1 := by
    rw [a.arc_fee b hd,hx,hr]
    refine le_trans (le_of_eq ?_) (of_decide_eq_true h.1)
    ring
  split_ifs with hi
  · have hh := h.2
    simp only [hi,if_true,Bool.and_eq_true] at hh
    refine ⟨huge,?_,?_,?_,?_⟩
    · rw [a.arc_fee b hd,hb,hr]
      refine le_trans (le_of_eq ?_) (of_decide_eq_true hh.1.1.1)
      ring
    · rw [a.arc_fee b hd,hb,hr]
      refine le_trans (le_of_eq ?_) (of_decide_eq_true hh.1.1.2)
      ring
    · rw [a.arc_fee b hd,hb,hr]
      refine le_trans (le_of_eq ?_) (of_decide_eq_true hh.1.2)
      ring
    · rw [a.arc_fee b hd,hb,ht]
      refine le_trans (le_of_eq ?_) (of_decide_eq_true hh.2)
      rw [div_pow]; field_simp
  · have hh := h.2
    simp only [if_neg hi] at hh
    refine ⟨huge,?_,hg hi⟩
    rw [a.arc_fee b hd,hq,hr]
    refine le_trans (le_of_eq ?_) (of_decide_eq_true hh)
    ring

def span (l r : Bool) := (if l then 0 else 900 : ℕ) + (if r then 0 else 900)

theorem meetBusy {s : Cert} (hm : a.met = true) (hy : a.busy = true)
    (h : a.passes = true) (l r : Bool)
    (hr : s.root = a.extra)
    (hx : maxFee s = a.xi * (if l || r then a.low else max a.low a.high)) :
    Bill s (a.pricesFor l r) (maxFee s) s.root (span l r) 1 0 ≤ a.k := by
  simp only [passes,hm,hy,if_true,Bool.and_eq_true,factor] at h
  have scale {f b e u : ℚ} (h : b * u^2 * (a.k/a.L) * f * e * a.xi ≤ a.k) :
      a.xi*f*(b*u^2*e*(a.k/a.L)) ≤ a.k := by linarith
  rw [hx,hr]
  simp only [Bill,pricesFor,pow_zero,pow_one,mul_one]
  cases l <;> cases r <;> norm_num only [span,Bool.false_or,Bool.true_or,
    Bool.false_eq_true,if_true,if_false,Nat.reduceAdd,pow_zero,mul_one]
  · exact scale (of_decide_eq_true h.2)
  · exact scale (of_decide_eq_true h.1.2)
  · exact scale (of_decide_eq_true h.1.1.2)
  · linarith only [of_decide_eq_true h.1.1.1]

theorem meetQuiet {s : Cert} (hm : a.met = true) (hy : a.busy = false)
    (h : a.passes = true) (l : Bool) (hr : s.root = a.extra)
    (hq : quietFee s = a.quiet) :
    Bill s (a.pricesFor l false) (quietFee s) s.root (if l then 0 else 900) 1 0 ≤ a.k := by
  simp only [passes,hm,hy,Bool.false_eq_true,if_true,if_false,Bool.and_eq_true,
    factor] at h
  rw [hq,hr]
  simp only [Bill,pricesFor,pow_zero,pow_one,mul_one]
  cases l <;> simp only [Bool.false_eq_true,if_true,if_false,pow_zero,mul_one]
  · refine le_trans (le_of_eq ?_) (of_decide_eq_true h.2)
    ring
  · refine le_trans (le_of_eq ?_) (of_decide_eq_true h.1)
    ring

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input
