import Paths
import Second
import Wire2755
import Field2755
import Signing2755
import TightCoverage

namespace Short2755
open Windows Coverage
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 100000

theorem sameDesign :
    Signing2755.PF = PF ∧ Signing2755.acc = acc ∧ Signing2755.tail = tail ∧
    (∀ i < 4, Signing2755.V i = V i ∧ Signing2755.N i = N i ∧
       Signing2755.CR i = CR i ∧ Signing2755.CT i = CT i) ∧
    (∀ u : ℕ, Signing2755.FS u = FS u + 65757) :=
  ⟨rfl, rfl, rfl, by decide +kernel, fun _ => rfl⟩

theorem sizing : Nat.Prime PF ∧ 2^1240 < tail.prod ∧ tail.prod ≤ 2^1248 ∧
    Signing2755.reserve = 65757 ∧
    Signing2755.z 0 * ZR * Signing2755.Uq 0 < 2^16 :=
  ⟨prime_PF, fits.1, fits.2.1, rfl, Signing2755.moment_lt⟩

structure PriceInput (w : Row) where
  r : Raw
  l : ℚ
  fit : Fits (r.norm l) (tightTarget w) ∨ Fits (r.norm l) (jointTarget w)
  light : ∀ d : ℚ, d = opt (r.norm l) (budget w) → 0 < d →
    acc*r.path (d/2^127)*2^127 ≤ acc*r.heavyM*2^127+l/(4*d)

def priceOK (w : Row) (r : Raw) (d : ℚ) :=
  acc*r.muLo < c ∧ r.heavyM ≤ r.muLo ∧ 0 < d ∧ 0 ≤ r.shift d ∧
  2*r.shift d + acc*r.heavyM ≤ 4*d ∧ r.Bs d+r.fire ≤ c+w.excess

theorem priced (w : Row) (hw : w ∈ tightTable) (i : PriceInput w) :
    ∃ d, priceOK w i.r d := by
  rcases i.fit with a | b
  · obtain ⟨ha, hb, d, hs⟩ := tightAll w hw i.r i.l a i.light
    exact ⟨d, ha, hb, hs⟩
  · obtain ⟨ha, hb, d, hs⟩ := rawBound w _ (jointValid w hw) i.r i.l b i.light
    exact ⟨d, ha, hb, hs⟩
-- The rates hypothesis still needs the distribution and the game reduction.
theorem fromPrices (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (inputs : ∀ w ∈ tightTable, PriceInput w)
    (rates : ∀ w (hw : w ∈ tightTable), w.lo ≤ q → q ≤ w.hi →
      ∀ d : ℚ, priceOK w (inputs w hw).r d →
      ∀ data : Second.Data, @Second.Good data w →
      ∃ t e : ℚ, p ≤ combined q t e ∧
        t ≤ tier * (q * tape w) + 2/2^160 ∧ e ≤ q * early w) :
    p ≤ q / 2^127 := by
  apply tightFromRates q low high
  intro w hw hl hh
  obtain ⟨d, hd⟩ := priced w hw (inputs w hw)
  obtain ⟨data, ok⟩ := Second.allGood w hw
  exact rates w hw hl hh d hd data ok

#print axioms Whole2049.combined
#print axioms Wire.all_salts
#print axioms fromPrices
#print axioms sameDesign
#print axioms sizing
#print axioms priced
end Short2755
