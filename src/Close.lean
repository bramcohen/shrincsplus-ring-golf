import Rect
import Signing131
import Next131
import Wire131
import AltField
import Digest

namespace Short2755.Primary
open Windows
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 100000
set_option maxRecDepth 10000

theorem dimensions :
    Nat.Prime Alt131.PF ∧ 2^1240 < Alt131.tail.prod ∧ Alt131.tail.prod ≤ 2^1248 ∧
    4121*2755/5024 - 2240 = 19 ∧
    Signing131.reserve = 44453 ∧ SigningNext131.reserve = 44454 ∧
    Signing131.z 0 * Alt131.ZR * Signing131.Uq 0 < 2^16 ∧
    SigningNext131.z 0 * Alt131.ZR * SigningNext131.Uq 0 ≥ 2^16 :=
  ⟨Alt131.prime_PF,Alt131.fits.1,Alt131.fits.2.1,Alt131.Wire.verify_cost.2.1,
   rfl,rfl,Signing131.moment_lt,SigningNext131.moment_ge⟩

def combined131 (q : ℕ) (t e : ℚ) : ℚ :=
  biasFactor * (t + (tier*e + 1/2^160) + (q*half131 + 1/2^366) + 33/10/2^130) + floorQ
theorem compose131 {m : Mode} {w : Row} (hw : OK m w) {q : ℕ} (hq : w.lo ≤ q)
    {t e : ℚ} (ht : t ≤ tier*(q*tape131 m w) + 2/2^160)
    (he : e ≤ q*early131 w) : combined131 q t e ≤ q * bill131 m w := by
  have hpos : 0 < (w.lo : ℚ) := by exact_mod_cast hw.1
  have hq' : (w.lo : ℚ) ≤ q := by exact_mod_cast hq
  have hr : Windows.residual ≤ q * (Windows.residual / w.lo) := by
    calc
      _ = (w.lo : ℚ) * (Windows.residual / w.lo) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hq' (by unfold Windows.residual; positivity)
  have hf : floorQ ≤ q * (floorQ / w.lo) := by
    calc
      _ = (w.lo : ℚ) * (floorQ / w.lo) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hq' (by unfold floorQ; positivity)
  have hh : t + (tier*e + 1/2^160) + (q*half131 + 1/2^366) + 33/10/2^130 ≤
      q * (tier * (tape131 m w + early131 w) + half131 + Windows.residual / w.lo) := by
    have ee := mul_le_mul_of_nonneg_left he (show 0 ≤ tier by unfold tier; positivity)
    unfold Windows.residual at hr ⊢
    linarith only [ht,ee,hr]
  have h := add_le_add (mul_le_mul_of_nonneg_left hh (show 0 ≤ biasFactor by unfold biasFactor; positivity)) hf
  unfold combined131 bill131 biasFactor at *
  linarith only [h]

def Conditions (m : Mode) (w : Row) (i : Evidence m w) : Prop :=
    let r := padded i
    i.r.muLo ≤ r.muLo ∧ acc*r.muLo < Alt131.c ∧ r.heavyM ≤ r.muLo ∧ 0 < D m ∧
    0 ≤ delta r m ∧ 2*delta r m+acc*r.heavyM ≤ 4*D m ∧
    total r m ≤ Alt131.c+cost (target m w) m/2^127

-- Only the row containing q is used. Applicability to actual paths
-- and the rate reduction are separate hypotheses.
theorem close (m : Mode) (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (inputs : ∀ w ∈ tightTable, Evidence m w)
    (rates : ∀ w (hw : w ∈ tightTable), w.lo ≤ q → q ≤ w.hi →
      Conditions m w (inputs w hw) → ∀ data, momentsOK data w →
      ∃ t e : ℚ, p ≤ allowance * combined131 q t e ∧
        t ≤ tier*(q*tape131 m w)+2/2^160 ∧ e ≤ q*early131 w) :
    p ≤ q * (limit m/2^127) := by
  obtain ⟨w,hw,hl,hh⟩ := tightCovered q low high
  obtain ⟨data,hd⟩ := moments131 w hw
  obtain ⟨t,e,h,ht,he⟩ := rates w hw hl hh (priced hw _) data hd
  have ok := checked m w hw
  obtain ⟨_,_,_,_,_,_,_,_,_,hb⟩ := ok
  refine h.trans ?_
  calc
    _ ≤ allowance * (q * bill131 m w) :=
      mul_le_mul_of_nonneg_left (compose131 (checked m w hw) hl ht he) (by unfold allowance; positivity)
    _ = q * (allowance * bill131 m w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

-- A sufficient reduction when the uniform quotient has been established
-- before exposing u. The continuation f may depend on both u and residue.
theorem viaRectangle {p b : ℚ} (y : ℕ) (f : ℕ → Fin 5 → ℚ)
    (hf : ∀ u r, 0 ≤ f u r) (hp : p ≤ Alt131.Bucket.cells y f)
    (hb : Alt131.Bucket.rectangle f ≤ b) : p ≤ allowance * b :=
  hp.trans ((Alt131.Bucket.dominate y f hf).trans
    (mul_le_mul_of_nonneg_left hb (by unfold allowance; positivity)))

#print axioms dimensions
#print axioms close
#print axioms viaRectangle
end Short2755.Primary
