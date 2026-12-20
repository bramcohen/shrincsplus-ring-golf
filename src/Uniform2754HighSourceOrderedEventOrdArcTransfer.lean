import Uniform2754HighSourceOrderedEventOrdDateSlice

/-! Discounts on a selected arc. The date transfer is instantiated at the
actual starts on the arc. Away from it no discount has to be paid. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Arc
open Finset
noncomputable section
local notation "C" => ZMod 2049
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

structure Model where
  s : Table
  mask : Finset C
  d : ℚ
  rates : s.Rates
  one : s.disc = 1
  d0 : 0 < d
  d1 : d ≤ 1
  pos : ∀ i, 0 < s.boost i
  ends : ∀ i h n, s.End i h n
  checks : ∀ i k r n m, s.allow i k r n m →
    ({ s with boost := fun j => s.boost j *
      (if j ∈ mask ∧ !(k || r) ∧ n then d else 1) } : Table).Local i k r n m

variable (a : Model) (K R : Finset C)

def paid := Dense.starts (K ∪ R) ∩ a.mask

def adjusted : Table :=
  { a.s with
    boost := fun i => a.s.boost i * (if i ∈ paid a K R then a.d else 1)
    allow := fun i k r n m => a.s.allow i k r n m ∧ k = decide (i ∈ K) ∧
      r = decide (i ∈ R) ∧ n = decide (i+1 ∈ K ∪ R) }

def cert : Cert where
  toTable := adjusted a K R
  rates := a.rates
  positive i := mul_pos (a.pos i) (by split; exacts [a.d0,zero_lt_one])
  ends := a.ends
  checks i k r n m h := by
    obtain ⟨h,hk,hr,hn⟩ := h
    have hc := a.checks i k r n m h
    have he : i ∈ paid a K R ↔ i ∈ a.mask ∧ !(k || r) ∧ n := by
      rw [hk,hr,hn]
      simp [paid,Dense.starts,and_comm,and_left_comm,and_assoc]
    simp only [Table.Local,Table.upper,Table.weight,adjusted,he] at hc ⊢
    exact hc

def reduced (p : Prices) (j : ℕ) : Prices := {p with M := p.M * a.d^j}

theorem corr (p : Prices) {L : ℚ}
    (h : (∏ i, a.s.boost i) * a.s.q^2049 ≤ p.M * L)
    {j : ℕ} (hj : j ≤ (paid a K R).card) :
    (∏ i, (cert a K R).boost i) * (cert a K R).q^2049 ≤ (reduced a p j).M * L := by
  change (∏ i, a.s.boost i * (if i ∈ paid a K R then a.d else 1)) * a.s.q^2049 ≤
    p.M * a.d^j * L
  rw [prod_mul_distrib,prod_ite_mem univ (paid a K R) (fun _ => a.d),univ_inter,prod_const,
    mul_right_comm,mul_right_comm p.M]
  have hz := mul_nonneg (prod_nonneg (s := univ) fun i _ => (a.pos i).le) (pow_nonneg a.rates.1.le 2049)
  exact mul_le_mul h (pow_le_pow_of_le_one a.d0.le a.d1 hj)
    (pow_nonneg a.d0.le _) (hz.trans h)

def refCert := cert a ∅ ∅

theorem valid {p : Prices} (h : Valid (refCert a) p) (j : ℕ) :
    Valid (cert a K R) (reduced a p j) :=
  ⟨h.eta0,h.eta1,h.rho0,h.rho1,by simpa only [refCert,cert,adjusted,reduced] using h.rateK,
    by simpa only [refCert,cert,adjusted,reduced] using h.rateR,
    mul_nonneg h.M0 (pow_nonneg a.d0.le _),
    by simpa only [quietFee,refCert,cert,adjusted] using h.quiet0,
    by simpa only [busyFee,refCert,cert,adjusted] using h.busy0⟩

def fee (p : Prices) (f b : ℚ) (t r j : ℕ) :=
  Bill (refCert a) (reduced a p j) f b t r 0

theorem pay_arc {p : Prices} (h : Valid (refCert a) p) (hr : R.card = 2)
    {n r : ℕ} (hkr : K.card ≤ n+r) {L : ℚ} (hL : 0 ≤ L)
    (hcorr : (∏ i, a.s.boost i) * a.s.q^2049 ≤ p.M * L)
    {f credit b : ℚ} (hf : 0 ≤ f) (hb : a.s.rate ≤ b) (hdis : Disjoint K R ∨ a.s.root ≤ b)
    {t u j : ℕ} (ht : t ≤ n+r) (hu : u ≤ r) (hj : j ≤ (paid a K R).card)
    (hc : fee a p f b t u j ≤ credit) :
    f * P (cert a K R) K R ≤ L * (credit * budget (refCert a) n r) := by
  have hbill : Bill (cert a K R) (reduced a p j) f b t u 0 ≤ credit := by
    simpa only [fee,Bill,refCert,cert,adjusted] using hc
  have hz := pay (valid a K R h j) hr hkr hL (corr a K R p hcorr hj) hf hb hdis ht hu (Nat.zero_le _) hbill
  simpa only [budget,refCert,cert,adjusted] using hz

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Arc
