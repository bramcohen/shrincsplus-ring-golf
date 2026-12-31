import OneMeasure
namespace Short2755.Primary.Grid.Join.Measure.Cap
open Windows Credit Coverage Second
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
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
end Short2755.Primary.Grid.Join.Measure.Cap
