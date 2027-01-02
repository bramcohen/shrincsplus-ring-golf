import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 28 9 5 WidthRun28B6.result
def mask : Nat := (eval% MaskColumns.widthMask "5DS!^RkongAakQ#W)gSn{Pk`*zFSYApBdsa_(n**vl!I&zlu{NAbRuK)0XW&&LyYsV&VCdbr?6)6j)*l!EazL5?2vpBo{}}xz=3wvltbjug4th0lBkUKwQO+&EmPg7cxjSDT<2D|s?EKIS+l#AN<~XW9mUSX)eL?3*F#ecA2+5=hd<Ddb?Q>1*w>WN*@Z4KQQpF}?Nmmf=I!2b^|_yd>m*dRdgjwSAy+GE|MwmoBVS~Vm8tC=2L7~eQ6@X3dKrRL+QLj8$mN1>KZuhTwSAL?19hMlww3(_%m8vaRFmaYBX#AOSrgx(ekdl+PE7bm0pm_n@x{1")
def result := mkRes 28 mask raw
theorem ok : Ok 28 mask raw := ok_of 28 mask raw (hf := M (M (M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 1)) (K mask raw 6 1)) (K mask raw 7 1)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B5
