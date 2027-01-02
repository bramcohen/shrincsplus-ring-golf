import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 20 8 8 WidthRun20B9.result
def mask : Nat := (eval% MaskColumns.widthMask "2#;Ra+)}8mVwGCm3%qjy2@*via~3O@wFMK3>Ih5YesIZ8fq=gzS(L7kPR~$1smWGRRKq&OZ:X;J<:S0;8gY>fHcW(zSRPf0IUp(m^&jk1R8}@(B?E%6K57t%|YuxZnuW;mn(ZCAS*u<fZ?<N")
def result := mkRes 20 mask raw
theorem ok : Ok 20 mask raw := ok_of 20 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B8
