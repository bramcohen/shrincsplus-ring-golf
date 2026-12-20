import Uniform2754HighSourceOrderedEventOrdDateTransfer

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date
open Finset
noncomputable section
local notation "C" => ZMod 2049

/-- In the budget, eta discounts each kid and rho each parent run.
M includes all position-dependent corrections divided by a lower bound
on the empty gas. -/
structure Prices where
  eta : ℚ
  rho : ℚ
  M : ℚ

def Bill (s : Cert) (p : Prices) (f b : ℚ) (t r d : ℕ) :=
  f * (p.M * b^2 * p.eta^t * p.rho^r * s.disc^d)

def quietFee (s : Cert) := s.cost false + 5 * (3 * s.force false false + s.force false true)

def busyFee (s : Cert) := 6 * s.cost false
def maxFee (s : Cert) := 6 * max (s.cost false) (s.cost true)

structure Valid (s : Cert) (p : Prices) : Prop where
  eta0 : 0 < p.eta
  eta1 : p.eta ≤ 1
  rho0 : 0 < p.rho
  rho1 : p.rho ≤ 1
  rateK : s.rate ≤ p.eta * s.kap
  rateR : s.rate ≤ p.eta * (p.rho * 6)
  M0 : 0 ≤ p.M
  quiet0 : 0 ≤ quietFee s
  busy0 : 0 ≤ busyFee s

/-- Four price checks suffice when the parent window is met. -/
structure Credited (s : Cert) (p : Prices) : Prop where
  huge : Bill s p (maxFee s) s.root 1900 1 0 ≤ 6
  large : Bill s p (busyFee s) s.root 1000 1 1 ≤ 6
  hit : Bill s p (busyFee s) s.root 0 1 2 ≤ 6
  quiet : Bill s p (quietFee s) s.root 0 1 1 ≤ 6

/-- Without credit the two roots force separate starts. The third start
on a window hit is combined with either length, run count or disjointness. -/
structure Uncredited (s : Cert) (p : Prices) : Prop where
  huge : Bill s p (maxFee s) s.root 1900 1 2 ≤ 1
  large : Bill s p (busyFee s) s.root 1000 1 2 ≤ 1
  long : Bill s p (busyFee s) s.root 500 1 3 ≤ 1
  many : Bill s p (busyFee s) s.root 0 2 3 ≤ 1
  short : Bill s p (busyFee s) s.rate 0 1 4 ≤ 1
  quiet : Bill s p (quietFee s) s.root 0 1 2 ≤ 1

def budget (s : Cert) (n r : ℕ) := 6^r * s.kap^n

theorem pay {s : Cert} {p : Prices} (h : Valid s p) {K R : Finset C} (hr : R.card = 2)
    {n r : ℕ} (hkr : K.card ≤ n+r) {L : ℚ} (hL : 0 ≤ L)
    (hcorr : (∏ i, s.boost i) * s.q^2049 ≤ p.M * L)
    {f credit b : ℚ} (hf : 0 ≤ f) (hb : s.rate ≤ b) (hdis : Disjoint K R ∨ s.root ≤ b)
    {t j d : ℕ} (ht : t ≤ n+r) (hj : j ≤ r) (hd : d ≤ (Dense.starts (K ∪ R)).card)
    (hc : Bill s p f b t j d ≤ credit) :
    f * P s K R ≤ L * (credit * budget s n r) := by
  obtain ⟨hq,hu,_,h0,h1,hk,_⟩ := s.rates
  have hM := h.M0
  have he := h.eta0
  have hρ := h.rho0
  have hp := pow_le_pow_right₀ hu hkr
  rw [pow_add] at hp
  have hu0 := zero_le_one.trans hu
  have hn := pow_le_pow_left₀ hu0 h.rateK n
  have hrr := pow_le_pow_left₀ hu0 h.rateR r
  rw [mul_pow] at hn
  rw [mul_pow,mul_pow] at hrr
  have hmain : s.rate^K.card ≤ p.eta^t * p.rho^j * budget s n r := by
    refine hp.trans ((mul_le_mul hn hrr (by positivity) (by positivity)).trans ?_)
    calc
      _ = p.eta^(n+r) * p.rho^r * (6^r * s.kap^n) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul
        (pow_le_pow_of_le_one he.le h.eta1 ht) (pow_le_pow_of_le_one hρ.le h.rho1 hj)
        (by positivity) (by positivity)) (by positivity)
  have hprod := product_le s K R b hb hdis
  rw [hr] at hprod
  have hq0 : 0 ≤ (∏ i, s.boost i) * s.q^2049 :=
    mul_nonneg (prod_nonneg fun i _ => (s.positive i).le) (by positivity)
  have hx := mul_le_mul hcorr hmain (pow_nonneg hu0 _) (mul_nonneg hM hL)
  have hd' := pow_le_pow_of_le_one h0.le h1 hd
  have hbgt : 0 ≤ budget s n r := by unfold budget; positivity
  have hh := mul_le_mul (mul_le_mul_of_nonneg_right hx (sq_nonneg b)) hd' (pow_nonneg h0.le _)
    (mul_nonneg (mul_nonneg (mul_nonneg hM hL) (le_trans (pow_nonneg hu0 _) hmain)) (sq_nonneg b))
  refine (mul_le_mul_of_nonneg_left (hprod.trans hh) hf).trans ?_
  calc
    _ = L * (Bill s p f b t j d * budget s n r) := by unfold Bill; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hbgt) hL

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date
