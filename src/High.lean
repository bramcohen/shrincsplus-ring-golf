import Background
namespace Short2755.Primary.Grid.Join.Measure.Cap
open Windows Credit Coverage Second
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

-- Use the same windows and high-load bins as the second moment check.
def byLoad [Data] (k : ℕ) : ℕ :=
  sm 36 (fun i => wy 1 k (29+i) * at2 Mt k (29+i)) + far (wy 1) (fun _ => 1) k
def high [Data] : ℚ :=
  s3 (fun k => sh 1 k * ((byLoad k : ℚ)/2^320)) + last 1

@[instance_reducible] def rowData (w : Row) : Data :=
  match w.cap with
  | 1024 => dataG
  | 611382492 => dataH
  | 2056437386 => dataI
  | 5333738689 => dataJ
  | 12148001999 => dataK
  | 23265933138 => dataL
  | 39128479546 => dataM
  | 55336026449 => dataN
  | _ => dataO

def U (w : Row) := @high (rowData w)
def F (w : Row) := @Second.fire (rowData w)

theorem table (w : Row) (hw : w ∈ tightTable) :
    (rowData w).cap = w.cap ∧
    acc * U w * 2^127 ≤ (Flex.t w).u ∧
    (Flex.t w).u < acc * U w * 2^127 + 1/10^12 ∧
    F w * 2^127 = (Flex.t w).f := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem fill {w : Row} (hw : w ∈ tightTable) (xs : List Background)
    (a : A xs ≤ (part false w).m) (b : B xs ≤ (part false w).h)
    (c : C xs / (4*d .equal) ≤ (part false w).l) (e : E xs ≤ (part false w).v) :
    Inactive w (background xs (U w) (F w)) :=
  backgroundOK xs _ _ a b c e (table w hw).2.1 (table w hw).2.2.2.le

theorem actual {w : Row} (hw : w ∈ tightTable) (xs : List Background) (u f : ℚ)
    (a : A xs ≤ (part false w).m) (b : B xs ≤ (part false w).h)
    (c : C xs / (4*d .equal) ≤ (part false w).l) (e : E xs ≤ (part false w).v)
    (hu : u ≤ U w) (hf : f ≤ F w) :
    Inactive w (background xs u f) := by
  have ha : 0 ≤ acc := by decide +kernel
  apply backgroundOK xs _ _ a b c e
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu ha)
      (by norm_num : (0:ℚ) ≤ 2^127)).trans (table w hw).2.1
  · exact (mul_le_mul_of_nonneg_right hf (by norm_num : (0:ℚ) ≤ 2^127)).trans
      (table w hw).2.2.2.le

#print axioms actual
#print axioms table
#print axioms fill
end Short2755.Primary.Grid.Join.Measure.Cap
