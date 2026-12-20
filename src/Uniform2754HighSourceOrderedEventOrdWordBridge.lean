import Uniform2754HighSourceOrderedEventOrdWordTemplate
import Uniform2754HighSourceOrderedEventOrdLocalSlice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.WordRecur
open Finset
noncomputable section
local notation "C" => ZMod 2049
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace Input
variable (a : Input) (fb : Bool) (z : C → Cell)

def table : Table where
  kap := a.k
  cap := a.cap
  bg := a.bg
  q := a.q
  rate := a.rate
  root := a.extra
  disc := 1
  near i := (z i).near
  boost i := (z i).boost
  allow i k r n m := (z i).allows k r ∧ (z (i+1)).flag.ok n ∧ (z (i+1+1)).flag.ok m
  bad := univ.filter fun i => ¬ (z i).good
  vec i := (z i).vec
  bE := a.be
  bO := a.bo
  cost := a.cost fb
  force := a.forced

def Grid := ∀ i : C, a.check fb (z i) (z (i+1)) (z (i+1+1)).flag = true

theorem localChecks (g : a.Grid fb z) (i : C) :
    0 < (z i).boost ∧ (∀ j n, (a.table fb z).End i j n) ∧
    (∀ k r n m, (a.table fb z).allow i k r n m →
      a.link fb (z i) (z (i+1)) k r n m = true) := by
  have h := g i
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,both_iff] at h
  refine ⟨h.1.1,?_,?_⟩
  · intro j n
    have hv := h.1.2 j n
    simp only [finish,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
      Bool.not_eq_true'] at hv
    refine ⟨hv.1.1,hv.1.2.1,hv.1.2.2,?_⟩
    intro hg
    have ht : (z i).good = true := by simpa [table] using hg
    exact hv.2.resolve_left (by simp [ht])
  · intro k r n m hl
    obtain ⟨hk,hn,hm⟩ := hl
    have ht := h.2 k r
    simp only [hk, Bool.not_true, Bool.false_or,both_iff] at ht
    have ht' := ht n
    simp only [hn,Bool.not_true,Bool.false_or,both_iff] at ht'
    simpa only [hm,Bool.not_true,Bool.false_or] using ht' m


theorem linked (g : a.Grid fb z) (i : C) (k r n m : Bool)
    (hl : (a.table fb z).allow i k r n m)
    (s : Table) (he : s = {a.table fb z with boost := s.boost})
    (hw : s.weight i k r n = a.weight (z i) k r n) : s.Local i k r n m := by
  have h := (a.localChecks fb z g i).2.2 k r n m hl
  simp only [link,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  unfold Table.Local
  rw [hw,he]
  refine ⟨h.1,?_⟩
  intro hg
  have ht : (z i).good = true := by simpa [table] using hg
  exact h.2.resolve_left (by simp [ht])

def make (g : a.Grid fb z) (rates : (a.table fb z).Rates)
    (disc : ∀ i, (z i).disc = 1) : Cert where
  toTable := a.table fb z
  rates := rates
  positive i := (a.localChecks fb z g i).1
  ends i := (a.localChecks fb z g i).2.1
  checks i k r n m h := a.linked fb z g i k r n m h _ rfl
    (by simp only [Table.weight,table,weight,disc])

def model (g : a.Grid fb z) (rates : (a.table fb z).Rates)
    (d0 : 0 < a.disc) (d1 : a.disc ≤ 1) (mask : Finset C)
    (disc : ∀ i, (z i).disc = if i ∈ mask then a.disc else 1) : Arc.Model where
  s := a.table fb z
  mask := mask
  d := a.disc
  rates := rates
  one := rfl
  d0 := d0
  d1 := d1
  pos i := (a.localChecks fb z g i).1
  ends i := (a.localChecks fb z g i).2.1
  checks i k r n m h := by
    apply a.linked fb z g i k r n m h _ rfl
    simp only [Table.weight,table,weight,disc]
    by_cases hi : i ∈ mask <;> cases k <;> cases r <;> cases n <;> simp [hi]; ring

end Input
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.WordRecur

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.WordRecur.Input
open Finset
noncomputable section
local notation "C" => ZMod 2049

def standard (a : Input) : Bool := decide (
  0 < a.q ∧ 1 ≤ a.rate ∧ a.rate ≤ a.extra ∧ 0 < a.k ∧ 0 ≤ a.bg ∧
  a.forced false false ≤ a.forced false true ∧
  0 < a.eta ∧ a.eta ≤ 1 ∧ a.k ≤ 6 ∧ 0 ≤ a.quiet ∧ 0 ≤ a.low ∧
  0 < a.disc ∧ a.disc ≤ 1)

def standardAt (i : Fin 31) (hill : Template) :=
  standard ⟨i,hill,false,0⟩ && standard ⟨i,hill,false,6⟩ &&
  standard ⟨i,hill,true,0⟩ && standard ⟨i,hill,true,6⟩ &&
  standard ⟨i,hill,true,7⟩ && standard ⟨i,hill,true,8⟩ && standard ⟨i,hill,true,9⟩

set_option maxHeartbeats 1000000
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
  (↑⌈a.q^2049 * 1000000000000⌉ / 1000000000000)

def pricesFor (l r : Bool) : Prices := ⟨a.eta,a.k/6,a.total l r⟩

theorem correction (l r : Bool)
    (hp : (∏ i, (z i).boost) = a.mult true l * a.mult false r)
    (hg : ∀ i, 0 < (z i).boost) :
    (∏ i, (z i).boost) * a.q^2049 ≤ (a.pricesFor l r).M := by
  change _ ≤ a.total l r
  unfold total
  rw [← hp]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => (hg i).le)
  exact (le_div_iff₀ (by norm_num : (0:ℚ) < 1000000000000)).mpr (Int.le_ceil _)

theorem valid {l r : Bool} (h : a.standard = true)
    (hp : (∏ i, (z i).boost) = a.mult true l * a.mult false r)
    (hg : ∀ i, 0 < (z i).boost)
    {s : Cert} (hk : s.kap = a.k) (hr : s.rate = a.rate)
    (hq : quietFee s = a.quiet) (hb : busyFee s = 6*a.low) :
    Valid s (a.pricesFor l r) := by
  unfold standard at h
  obtain ⟨hpos,_,_,hk0,_,_,he,he1,hk1,hq0,hl,_⟩ := of_decide_eq_true h
  refine ⟨he,he1,div_pos hk0 (by norm_num),?_,?_,?_,?_,hq0.trans hq.ge,?_⟩
  · change a.k / 6 ≤ 1
    linarith
  · rw [hr,hk]; exact le_rfl
  · rw [hr]; change a.eta * a.k ≤ a.eta * (a.k / 6 * 6)
    exact le_of_eq (by ring)
  · exact (mul_nonneg (prod_nonneg fun i _ => (hg i).le)
      (pow_nonneg hpos.le _)).trans (a.correction z l r hp hg)
  · rw [hb]; exact mul_nonneg (by norm_num) hl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.WordRecur.Input

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.WordRecur.Input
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.WordRecur.Input
