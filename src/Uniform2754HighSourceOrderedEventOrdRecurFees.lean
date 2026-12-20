import Uniform2754HighSourceOrderedEventOrdRecurBasic

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input
open Finset
noncomputable section
local notation "C" => ZMod 2049
set_option maxHeartbeats 1000000

variable (a : Input)

theorem factor (l r : Bool) :
    a.price l r = a.total l r * a.extra^2 * (a.k/6) := rfl

theorem arc_fee (b : Arc.Model) (hd : b.d = a.disc)
    (f y : ℚ) (t u j : ℕ) :
    Arc.fee b (a.pricesFor false false) f y t u j =
      f * (a.total false false * a.disc^j * y^2 * a.eta^t * (a.k/6)^u) := by
  simp only [Arc.fee,Bill,pricesFor,Arc.reduced,hd,pow_zero,mul_one]

theorem missPrice {b : Arc.Model} (hm : a.met = false) (h : a.passes = true)
    (hd : b.d = a.disc) (hr : b.s.root = a.extra) (ht : b.s.rate = a.rate)
    (h0 : 0 < a.extra)
    (hq : quietFee (Arc.refCert b) = a.quiet)
    (hb : busyFee (Arc.refCert b) = 6 * a.low)
    (hx : maxFee (Arc.refCert b) = 6 * max a.low a.high)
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
      field_simp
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
    (hx : maxFee s = 6 * (if l || r then a.low else max a.low a.high)) :
    Bill s (a.pricesFor l r) (maxFee s) s.root (span l r) 1 0 ≤ 6 := by
  simp only [passes,hm,hy,if_true,Bool.and_eq_true,factor] at h
  have scale {f b e u : ℚ} (h : b * u^2 * (a.k/6) * f * e ≤ 1) :
      6*f*(b*u^2*e*(a.k/6)) ≤ 6 := by linarith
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
    Bill s (a.pricesFor l false) (quietFee s) s.root (if l then 0 else 900) 1 0 ≤ 6 := by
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input
