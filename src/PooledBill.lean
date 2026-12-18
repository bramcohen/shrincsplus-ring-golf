import Price
namespace Short2755.Primary.Flex
open Windows Coverage Credit
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000

structure Bill where
  direct : ℚ
  repairs : ℚ
  separable : ℚ
  finalRound : ℚ
  earlier : ℚ
  other : ℚ

def Bill.priced (x : Bill) :=
  x.direct + x.repairs + x.separable + x.finalRound + x.earlier

-- Each field is in payment units, before division by the reference mean.
-- One joint ceiling permits offsets between all active categories.
structure Account (w : Row) (r : Raw) (x : Bill) : Prop where
  mean : (r.norm 0).m ≤ (part false w).m + ratio*(part true w).m
  high : (r.norm 0).u ≤ (t w).u
  fire : (r.norm 0).f ≤ (t w).f
  heavy : 0 ≤ (r.norm 0).h ∧ (r.norm 0).h ≤ (r.norm 0).m
  lower : (r.norm 0).h ≤ payAll r
  cover : payAll r ≤ inactive w + (x.priced + x.other)
  fits : x.other ≤ active w - x.priced

theorem Account.bounds {w : Row} {r : Raw} {x : Bill} (h : Account w r x) :
    Bounds w r := by
  refine ⟨h.mean,h.high,h.fire,h.heavy,h.lower,?_⟩
  unfold budget
  linarith only [h.cover,h.fits]

theorem pooledClose (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (raw : Row → Raw) (inputs : ∀ w ∈ tightTable, ∃ x, Account w (raw w) x)
    (rates : ∀ w (_hw : w ∈ tightTable), w.lo ≤ q → q ≤ w.hi →
      Ready w (raw w) → ∀ data, momentsOK data w →
      ∃ t e : ℚ, p ≤ allowance * combined131 q t e ∧
        t ≤ tier*(q*tape131 .equal w)+2/2^160 ∧ e ≤ q*early131 w) :
    p ≤ q * (tighter/2^127) := by
  apply closeTighter q low high p raw _ rates
  intro w hw
  obtain ⟨_,h⟩ := inputs w hw
  exact h.bounds
#print axioms pooledClose
end Short2755.Primary.Flex
