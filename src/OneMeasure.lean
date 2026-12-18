import JoinCost
import Whole
namespace Short2755.Primary.Grid.Join.Measure
open Windows Credit Coverage Shared ShrincsGolfCandidate.CodeW
set_option maxHeartbeats 5000000
noncomputable section

def scale : ℚ := acc * 2^127
theorem scale_pos : 0 < scale := by decide +kernel
def mean (es : List Entry) := (es.map fun e => e.weight * e.observed).sum
def excess (es : List Entry) := (es.map Entry.excess).sum
def square (es : List Entry) := (es.map Entry.square).sum

theorem moments (es : List Entry) :
    0 ≤ excess es ∧ excess es ≤ mean es ∧ 0 ≤ square es := by
  induction es with
  | nil => simp [mean, excess, square]
  | cons e es ih =>
    obtain ⟨a,b,c⟩ := ih
    have hd := (repricing .equal).1
    have nn : 0 ≤ clip e.observed := le_min e.nonneg (by positivity)
    have le : clip e.observed ≤ e.observed := min_le_left _ _
    exact ⟨add_nonneg (mul_nonneg e.pos (sub_nonneg.mpr le)) a,
      add_le_add (mul_le_mul_of_nonneg_left (sub_le_self _ nn) e.pos) b,
      add_nonneg (mul_nonneg e.pos (sq_nonneg _)) c⟩

-- Keep the inactive cells in r. Place all supplementary mass z in heavy.
-- Pooled accounting stores the whole active clipped square in off.
def pool (r : Raw) (es : List Entry) (z : ℚ) : Raw :=
  {r with muLo := r.muLo + (mean es + z)/scale
          heavyM := r.heavyM + (excess es + z)/scale
          off := r.off + square es / scale^2
          path := fun a => r.path a + (excess es + z)/scale}

theorem normal (r : Raw) (es : List Entry) (z : ℚ) :
    ((pool r es z).norm 0).m = (r.norm 0).m + (mean es + z) ∧
    ((pool r es z).norm 0).h = (r.norm 0).h + (excess es + z) ∧
    ((pool r es z).norm 0).v = (r.norm 0).v + square es ∧
    acc * (pool r es z).path (D .equal)*2^127 =
       acc*r.path (D .equal)*2^127 + (excess es + z) := by
  have sc : ∀ x y : ℚ, acc*(x+y/scale)*2^127 = acc*x*2^127+y := by
    intro x y
    rw [mul_add,add_mul, mul_right_comm acc (y/scale),←show scale = acc*2^127 from rfl,
      mul_div_cancel₀ _ (ne_of_gt scale_pos)]
  refine ⟨sc _ _,sc _ _,?_,sc _ _⟩
  simp only [pool, Raw.norm, mul_add, add_mul]
  rw [mul_right_comm (acc^2) (square es/scale^2), ← mul_pow]
  change _ + scale^2 * (square es/scale^2) = _
  rw [mul_div_cancel₀ _ (pow_ne_zero _ scale_pos.ne')]

structure Inactive (w : Row) (r : Raw) : Prop where
  mean : (r.norm 0).m ≤ (part false w).m
  high : (r.norm 0).u ≤ (Flex.t w).u
  fire : (r.norm 0).f ≤ (Flex.t w).f
  heavy : 0 ≤ (r.norm 0).h ∧ (r.norm 0).h ≤ (r.norm 0).m
  lower : (r.norm 0).h ≤ Flex.payAll r
  path : acc*r.path (D .equal)*2^127 ≤ (part false w).h + (part false w).l
  variance : (r.norm 0).v ≤ (part false w).v

def witness {w : Row} {r : Raw} (b : Inactive w r) (es : List Entry)
    (z : ℚ) (hz : 0 ≤ z) (first : mean es + z ≤ Flex.ratio * (part true w).m) :
    Witness w (pool r es z) := by
  have m := (normal r es z).1
  have h := (normal r es z).2.1
  have v := (normal r es z).2.2.1
  have p := (normal r es z).2.2.2
  have nn := (moments es).1
  have hm := (moments es).2.1
  have s := (moments es).2.2
  have hd := (repricing .equal).1
  refine ⟨es,z,?_,b.high,b.fire,?_,?_,?_,?_⟩
  · rw [m]; exact add_le_add b.mean first
  · rw [h,m]
    exact ⟨add_nonneg b.heavy.1 (add_nonneg nn hz),add_le_add b.heavy.2 (add_le_add hm le_rfl)⟩
  · have l := b.lower
    unfold Flex.payAll Shared.payAll at l ⊢
    rw [h,p,v,add_div]
    have sq := div_nonneg s (show 0 ≤ 4*d .equal by positivity)
    linarith only [l,sq]
  · rw [p,←add_assoc]
    exact add_le_add (add_le_add b.path le_rfl) le_rfl
  · rw [v]
    exact add_le_add b.variance le_rfl

variable {w : Row} {r : Raw} (b : Inactive w r) (es : List Entry)
    (z : ℚ) (hz : 0 ≤ z) (first : mean es + z ≤ Flex.ratio * (part true w).m)

@[simp] theorem witness_es : (witness b es z hz first).es = es := rfl
@[simp] theorem witness_extra : (witness b es z hz first).extra = z := rfl

#print axioms witness
end
end Short2755.Primary.Grid.Join.Measure
