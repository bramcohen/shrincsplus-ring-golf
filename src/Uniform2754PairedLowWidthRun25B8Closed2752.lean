import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 25 8 8 WidthRun25B9.result
def mask : Nat := (eval% MaskColumns.widthMask "uR&^RtjW4gz>X@kmpdIOLz!iX+B?xc`M#Iw8fB?n*UEW:K!<Hv^a@V{P4&uAU)0=nX0<W0hika<vHBc:ycdAGw;^xtHblOa0a7tcide{6QLJnh=Cb)8A{ykeUrYKKM{#5_Y|k%yt$kijfdFXmx!eYt<MQ_;Ec0^SW&6^z4<sF6")
def result := mkRes 25 mask raw
theorem ok : Ok 25 mask raw := ok_of 25 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B8
