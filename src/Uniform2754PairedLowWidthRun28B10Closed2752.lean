import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 28 9 10 (memo (fastFinish 28))
def mask : Nat := (eval% MaskColumns.widthMask "1N6JE!W=*F^hH{r#N_n%m%WOz$LFAnhs?)XB#_*1Xn#0Eixs9!y{p:0{Pz$Y08gXohZNQi15I%244Iab<Uf)sWmSlcU>BQ?H?PH+jTTZ0J<rwKJ}fynN*s4C#o5wi4E6$(K8#*rhZ5;;CHe;P&>+5jTBayH6pK$XCG!9pG>%Gh4*3n#F;d2&kPnFW@BH#0eJU:;NJhDeO;W20<G:kLmZxXH5@lhi")
def result := mkRes 28 mask raw
theorem ok : Ok 28 mask raw := ok_of 28 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B10
