import OneMeasure
namespace Short2755.Primary.Grid.Join.Measure
open Windows Credit Coverage Shared
set_option maxHeartbeats 4000000
noncomputable section

-- Inactive histories can use arbitrary valid heavy/light splits.
structure Background where
  weight : ℚ
  nonneg : 0 ≤ weight
  heavy : ℚ
  positive : 0 ≤ heavy
  lights : List Path

def lit (ps : List Path) := (ps.map Path.value).sum
def diagonal (ps : List Path) := (ps.map (fun x => x.value ^ 2)).sum

theorem parts (ps : List Path) :
    0 ≤ lit ps ∧ 0 ≤ diagonal ps ∧ 0 ≤ uncut ps ∧ diagonal ps + uncut ps = lit ps ^ 2 := by
  induction ps with
  | nil => simp [lit, diagonal, uncut]
  | cons p ps ih =>
    obtain ⟨a,b,c,e⟩ := ih
    have x := p.pos
    refine ⟨add_nonneg x a, add_nonneg (sq_nonneg _) b,
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) x) a) c, ?_⟩
    simp only [lit, diagonal, uncut, List.map_cons, List.sum_cons] at *
    linarith only [e]

def A (xs : List Background) := (xs.map (fun i => i.weight*(i.heavy + lit i.lights))).sum
def B (xs : List Background) := (xs.map (fun i => i.weight*i.heavy)).sum
def C (xs : List Background) := (xs.map (fun i => i.weight*diagonal i.lights)).sum
def E (xs : List Background) := (xs.map (fun i => i.weight*uncut i.lights)).sum

theorem bgPos (xs : List Background) :
    0 ≤ B xs ∧ B xs ≤ A xs ∧ 0 ≤ C xs ∧ 0 ≤ E xs := by
  induction xs with
  | nil => simp [A,B,C,E]
  | cons i xs ih =>
    obtain ⟨l,c,e,_⟩ := parts i.lights
    obtain ⟨a,b,c',e'⟩ := ih
    exact ⟨add_nonneg (mul_nonneg i.nonneg i.positive) a,
      add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right l) i.nonneg) b,
      add_nonneg (mul_nonneg i.nonneg c) c',add_nonneg (mul_nonneg i.nonneg e) e'⟩

def background (xs : List Background) (high fire : ℚ) : Raw :=
  ⟨A xs / scale, B xs / scale, high, fire, E xs / scale^2,
    fun u => (B xs + C xs / (4*(2^127*u))) / scale⟩

theorem normScalar (x : ℚ) : acc * (x/scale) * 2^127 = x := by
  rw [mul_right_comm]
  exact mul_div_cancel₀ _ scale_pos.ne'

theorem normSquare (x : ℚ) : acc^2 * (x/scale^2) * (2^127)^2 = x := by
  rw [mul_right_comm,← mul_pow]
  exact mul_div_cancel₀ _ (pow_ne_zero _ scale_pos.ne')

theorem backgroundOK {w : Row} (xs : List Background) (high fire : ℚ)
    (a : A xs ≤ (part false w).m) (b : B xs ≤ (part false w).h)
    (c : C xs / (4*d .equal) ≤ (part false w).l) (e : E xs ≤ (part false w).v)
    (u : acc*high*2^127 ≤ (Flex.t w).u) (f : fire*2^127 ≤ (Flex.t w).f) :
    Inactive w (background xs high fire) := by
  have h : (2:ℚ)^127 * D .equal = d .equal := by unfold D; field_simp
  have dpos : 0 ≤ 4*d .equal := mul_nonneg (by norm_num) (repricing .equal).1.le
  obtain ⟨bn,ba,cn,en⟩ := bgPos xs
  constructor <;> simp only [background, Flex.payAll, Shared.payAll, Raw.norm, normScalar, normSquare, h]
  · exact a
  · exact u
  · exact f
  · exact ⟨bn,ba⟩
  · exact (le_add_of_nonneg_right (div_nonneg cn dpos)).trans
      (le_add_of_nonneg_right (div_nonneg en dpos))
  · exact add_le_add b c
  · exact e

-- Move an active diagonal from off into path. This changes neither the
-- normalized bill nor any other input to Bounds.
def shiftDiagonal (r : Raw) (diagonalMass : ℚ) : Raw :=
  {r with off := r.off - diagonalMass/scale^2
          path := fun u => r.path u + (diagonalMass/(4*(2^127*u)))/scale}

theorem preserve (r : Raw) (v : ℚ) :
    Flex.payAll (shiftDiagonal r v) = Flex.payAll r := by
  have h : (2:ℚ)^127 * D .equal = d .equal := by unfold D; field_simp
  simp only [Flex.payAll, Shared.payAll, Raw.norm, shiftDiagonal, h, mul_add,
    mul_sub, add_mul, sub_mul, normScalar, normSquare]
  ring

theorem splitBounds {w : Row} {r : Raw} (b : Flex.Bounds w r) (v : ℚ) :
    Flex.Bounds w (shiftDiagonal r v) := by
  refine ⟨b.mean,b.high,b.fire,b.heavy,?_,?_⟩
  · rw [preserve]; exact b.lower
  · rw [preserve]; exact b.combined

#print axioms backgroundOK
#print axioms splitBounds
end
end Short2755.Primary.Grid.Join.Measure
