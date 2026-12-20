import Uniform2754HighSourceOrderedEventOrdRecurBridge

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input
open Finset
noncomputable section
local notation "C" => ZMod 2049

def standard (a : Input) : Bool := decide (
  0 < a.q ∧ 1 ≤ a.rate ∧ a.rate ≤ a.extra ∧ 0 < a.k ∧ 0 ≤ a.bg ∧
  a.forced false false ≤ a.forced false true ∧
  0 < a.eta ∧ a.eta ≤ 1 ∧ a.k ≤ 6 ∧ 0 ≤ a.quiet ∧ 0 ≤ a.low ∧
  0 < a.disc ∧ a.disc ≤ 1)

def standardAt (i : Fin 31) (hill : Bool) :=
  standard ⟨i,hill,false,0⟩ && standard ⟨i,hill,false,6⟩ &&
  standard ⟨i,hill,true,0⟩ && standard ⟨i,hill,true,6⟩ &&
  standard ⟨i,hill,true,7⟩ && standard ⟨i,hill,true,8⟩ && standard ⟨i,hill,true,9⟩

set_option maxHeartbeats 1000000
theorem standard_all : ∀ i : Fin 31, standardAt i false = true := by decide +kernel
theorem standard_hill : standardAt 0 true = true := by decide +kernel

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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input
