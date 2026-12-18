import Uniform2754ChainDetailedPages
import Uniform2754ChainCompactSelect
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]


def rates (q u b A : ℕ) (s : Mix.State) : Selection.Rates :=
  ⟨q-(s.k+s.x+s.y+s.h),s.h,q-s.k,Small.Packed.num u b,Small.Packed.den u b,A,End.S⟩

theorem rates_valid {q u b A : ℕ} {s : Mix.State}
    (ha : 0 < A) (hc : Mix.count s ≤ ChainCompact.Page.cap q)
    (hu : Width u) (hb : b < 11) : Selection.Valid (rates q u b A s) := by
  refine ⟨?_,(Small.Packed.denom_rate hu b hb).1,ha,show 0 < End.S by decide⟩
  simp only [rates]
  unfold Mix.count ChainCompact.Page.cap at hc
  omega

def ordinary (c : Selection.Rates) (v : Selection.Prices) (t l : ℕ) :=
  Mix.unitPrice (Selection.volume c) v.P l t / (Group.hFee (Group.spikeH l)^l)
def spike (c : Selection.Rates) (v : Selection.Prices) := (v.W:ℚ)/Selection.volume c
def pad (c : Selection.Rates) (v : Selection.Prices) (m : ℕ) :=
  (v.Z m:ℚ)/Selection.volume c

def offers (c : Selection.Rates) (v : Selection.Prices) : Group.Rows :=
  fun t l sw => (if sw then spike c v else ordinary c v t l) +
    Small.waived (pad c v) 1 t l sw

theorem quoted (q u b A : ℕ) (s : Mix.State) (v : Selection.Prices)
    (hc : Mix.count s ≤ ChainCompact.Page.cap q) (hu : Width u) (hb : b < 11) :
    Group.diagonal (q-Mix.count s) s.w s.h (Group.estimate u b (offers (rates q u b A s) v)) ≤
      Selection.Q (rates q u b A s) v s.w := by
  let c := rates q u b A s
  have n : c.n = q-Mix.count s+s.w := by
    simp only [c,rates]
    unfold Mix.count ChainCompact.Page.cap at *
    omega
  have er := (Small.Packed.denom_rate hu b hb).2
  unfold Selection.Q
  rw [n,show ((rates q u b A s).p:ℚ)/(rates q u b A s).d = Group.rFee u b from er.symm]
  apply Small.price_bound
  · simp only [rates]
    unfold Mix.count ChainCompact.Page.cap at *
    omega
  · rw [er];positivity
  · intro;positivity
  · intro l _ t _
    by_cases h : l=1
    · subst l
      simp [Small.localPrice,offers,ordinary,Small.waived,pad,Group.hFee,Group.spikeH]
    simp [Small.localPrice,offers,ordinary,Small.waived,pad,Group.hFee,Group.spikeH,h,mul_add]
    rw [mul_div_cancel₀ _ (by positivity)]
  simp [Small.delta,offers,spike,ordinary,Small.waived,Mix.single,Mix.unitPrice]
  ring_nf
  exact le_rfl
end
end Uniform2754.ChainDetailed
