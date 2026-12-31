import Uniform2754IncompleteD1SelectedPrice

/-! Integer interpolation at the 2^320 class scale. See docs/reduction/D1Round2752.md. -/
namespace Uniform2754.D1.Fresh.Round2752
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false

def den (u b c : ℕ) := (u-1)^b * b.descFactorial c

theorem denPos {u b c : ℕ} (hu : 1 < u) (hc : c ≤ b) : 0 < den u b c :=
  Nat.mul_pos (pow_pos (by omega : 0 < u-1) _) (Nat.descFactorial_pos.mpr hc)

theorem basisEq {u : ℕ} (hu : 1 < u) (b c : ℕ) :
    basis u b c = (den u b c : ℚ) / u^b := by
  unfold basis den
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hu.le, Nat.cast_one, div_pow]
  ring

def blend (u c q l r : ℕ) (x : ℕ → ℕ) : ℕ × ℕ :=
  if l ≠ 0 ∧ c ≤ l ∧ l < r then
    ((r-q)*(u^l*x l)*den u r c + (q-l)*(u^r*x r)*den u l c,
      (r-l)*den u l c*den u r c)
  else (u^r*x r, den u r c)

theorem blendPos {u c q l r : ℕ} (hu : 1 < u) (hc : c ≤ q) (hr : q ≤ r)
    (x : ℕ → ℕ) : 0 < (blend u c q l r x).2 := by
  unfold blend
  split
  · rename_i ok
    exact Nat.mul_pos (Nat.mul_pos (by omega) (denPos hu ok.2.1)) (denPos hu (hc.trans hr))
  exact denPos hu (hc.trans hr)

def unitPrice (u c b : ℕ) (x : ℕ → ℕ) : ℚ := (x b : ℚ) / 2^256 / basis u b c

theorem unitEq {u c b : ℕ} (hu : 1 < u) (hc : c ≤ b) (x : ℕ → ℕ) :
    unitPrice u c b x = ((u^b*x b : ℕ) : ℚ) / ((den u b c : ℚ) * 2^256) := by
  have pos : 0 < (u : ℚ) := by exact_mod_cast (show 0 < u by omega)
  have dd : 0 < (den u b c : ℚ) := by exact_mod_cast denPos hu hc
  rw [unitPrice, basisEq hu, Nat.cast_mul, Nat.cast_pow]
  field_simp

theorem blendEq {u c q l r : ℕ} (hu : 1 < u) (hc : c ≤ q) (hl : l ≤ q)
    (hr : q ≤ r) (x : ℕ → ℕ) :
    (if l = 0 then unitPrice u c r x else
      envelope c l q r (unitPrice u c l x) (unitPrice u c r x)) =
      (blend u c q l r x).1 / ((blend u c q l r x).2 * (2:ℚ)^256) := by
  by_cases ok : l ≠ 0 ∧ c ≤ l ∧ l < r
  · rw [if_neg ok.1, envelope, if_pos ok.2, interpolate,
        unitEq hu ok.2.1, unitEq hu (hc.trans hr), blend, if_pos ok]
    have dl : 0 < (den u l c : ℚ) := by exact_mod_cast denPos hu ok.2.1
    have dr : 0 < (den u r c : ℚ) := by exact_mod_cast denPos hu (hc.trans hr)
    have gap : 0 < (r:ℚ)-l := sub_pos.mpr (by exact_mod_cast ok.2.2)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_sub hl, Nat.cast_sub ok.2.2.le]
    field_simp
  rw [blend, if_neg ok]
  by_cases zero : l = 0
  · rw [if_pos zero]
    exact unitEq hu (hc.trans hr) x
  rw [if_neg zero, envelope, if_neg (fun h => ok ⟨zero,h⟩)]
  exact unitEq hu (hc.trans hr) x

def check (u c q : ℕ) (anchors : List ℕ) (x : ℕ → ℕ) (K : ℕ) :=
  let p := bracket q anchors
  let z := blend u c q p.1 p.2 x
  decide (2^64 * den u q c * z.1 ≤ K * (u^q * z.2))

theorem sound {u c q : ℕ} (hu : 1 < u) (hc : c ≤ q) (hq : q ≤ 28)
    (anchors : List ℕ) (x : ℕ → ℕ) (K : ℕ) (h : check u c q anchors x K = true) :
    selectedPrice u c q anchors (fun b => (x b : ℚ) / 2^256) * 2^320 ≤ K := by
  let p := bracket q anchors
  let z := blend u c q p.1 p.2 x
  have spec := bracketSpec q hq anchors
  have bp := blendEq hu hc spec.1 spec.2.1 x
  have pos : 0 < (u : ℚ) := by exact_mod_cast (show 0 < u by omega)
  have dp : 0 < (z.2 : ℚ) := by exact_mod_cast blendPos hu hc spec.2.1 x
  change basis u q c * (if p.1 = 0 then unitPrice u c p.2 x else
    envelope c p.1 q p.2 (unitPrice u c p.1 x) (unitPrice u c p.2 x)) * 2^320 ≤ (K:ℚ)
  rw [bp, basisEq hu]
  have hn : 2^64 * den u q c * z.1 ≤ K * (u^q*z.2) := of_decide_eq_true h
  calc
    _ = (2^64 * (den u q c : ℚ) * z.1) / ((u:ℚ)^q * z.2) := by
      change (den u q c : ℚ) / (u:ℚ)^q * ((z.1 : ℚ) / ((z.2 : ℚ)*2^256)) * 2^320 = _
      field_simp
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hn)

#print axioms denPos
#print axioms basisEq
#print axioms blendPos
#print axioms unitEq
#print axioms blendEq
#print axioms sound
end Uniform2754.D1.Fresh.Round2752
