import Uniform2754ChainCompactMixRoute
import Uniform2754ChainCompactMixQuote
namespace Uniform2754.ChainCompact.Mix
open Cell Uniform2754.Small Short2755.Primary.RootGame.Alias29.Reentry
open ChainBins.Group
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000
set_option exponentiation.threshold 100000

structure Input where
  src : Prices
  dst : Prices
  rows : ℕ → ℕ → List Outcome
  T : ℕ → ℕ

def start : State := ⟨2,0,0,1,1⟩
def denBase : ℕ := 2048*1445*(16*1445)^2
def rowScale (m : ℕ) : ℕ := (32768*1445)^(6-m)
def common : ℕ := 4*100^17*denBase*rowScale 0
def denominator : ℕ := common*2^244

/-- Role zero counts t+l jointly. The synthetic role uses 0,1 as its
lookup key while its physical transition uses 1,0. -/
def detail (p : Input) (role t l : ℕ) : List Entry :=
  (p.rows role (if role=0 then t+l else t+l-1)).map (entry p.dst start t l)

def waived (p : Input) (t l : ℕ) :=
  ((p.rows 0 (t+l)).map (spill p.T 17 start t l)).sum

def localNum (p : Input) (ev : List Entry → ℕ → ℕ) (i l t : ℕ) :=
  let z := rowScale (t+l)
  if 4 < t+l then z * 4 * 4^l * waived p t l
  else
    let price := fun r => ev (detail p r t l) i
    z * 100^17 * (if l=1 then spike (price 1) (price 2) (price 5) (price 6)
      else 4 * price 0)

def taggedW (p : Input) (ev : List Entry → ℕ → ℕ) (i : ℕ) :=
  rowScale 1 * 100^17 * 4 * ev (detail p 1 1 0) i

def test (p : Input) : Bool :=
  (List.range 66).all fun i => decide
    (bill (localNum p fast i) (taggedW p fast i) ≤ common * atLane p.src start i)

theorem test_sound (p : Input) (h : test p = true) (i : ℕ) (hi : i < 66) :
    bill (localNum p total i) (taggedW p total i) ≤ common * atLane p.src start i := by
  have he : localNum p fast i = localNum p total i := by
    funext l t
    simp only [localNum,fast_eq _ i hi]
  have hw : taggedW p fast i = taggedW p total i := by
    simp only [taggedW,fast_eq _ i hi]
  rw [←he,←hw]
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))

def P (p : Input) (i : ℕ) := unitPrice denominator (localNum p total i)
def correction (p : Input) (i : ℕ) := single denominator (localNum p total i) (taggedW p total i)
def price (p : Input) (i : ℕ) : ℚ := atLane p.src start i / (2:ℚ)^244

theorem scaled_aux (A r n v : ℕ) (ha : 0 < A) (h : n ≤ A*v) :
    (n:ℚ)/((A*2^r : ℕ):ℚ) ≤ (v:ℚ)/(2:ℚ)^r := by
  have h' : (n:ℚ) ≤ A*(v:ℚ) := by exact_mod_cast h
  have hd : 0 < (A:ℚ) := by exact_mod_cast ha
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hd).mpr (by simpa [mul_comm] using h')) (by positivity)

theorem scaled (n v : ℕ) (h : n ≤ common*v) :
    (n:ℚ)/denominator ≤ (v:ℚ)/(2:ℚ)^244 :=
  scaled_aux common 244 n v (by decide) h

theorem to_quote (p : Input) (h : test p = true) (i : ℕ) (hi : i < 66) :
    quote 5 1 6 1 (correction p i) (P p i) (fun _ => 0) 1 ≤ price p i := by
  rw [correction,P,quoted]
  exact scaled _ _ (test_sound p h i hi)

theorem to_group (p : Input) (h : test p = true) (i : ℕ) (hi : i < 66)
    (u b : ℕ) (R : Rows) (hr : rFee u b = 1)
    (cost : ∀ l ≤ 1, ∀ t ≤ 5, localPrice R l t ≤ P p i l t)
    (single : delta R ≤ correction p i) :
    diagonal 4 1 1 (estimate u b R) ≤ price p i := by
  exact (from_bill _ _ _ _ _ R hr cost single).trans (scaled _ _ (test_sound p h i hi))

#print axioms to_group
end Uniform2754.ChainCompact.Mix
