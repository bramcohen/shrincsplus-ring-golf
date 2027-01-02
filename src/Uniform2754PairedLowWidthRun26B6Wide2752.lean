import ShrinkWidthRows2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun26B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun26B7.result
def raw := trimStage Profile28B7.data 26 9 6 source
def mask : Nat := (eval% MaskColumns.widthMask "1hsd*Rasj3T_oEz8ASeBK-s3M)Yh=9?7!Lg$NlsA*@8N*Mr!Q<bv!$eHnJS~iNOB!?~wB$=t)<!zAH=B`Y0&Te>NJ2T?gAO)~xPv~qS;?1%YO_iGJ`pWUh|;M~z9ZH>`L(8`5jQip;vI;~OjHFnb9SHHg6Hj1GkqeT<Sd@?u`&SqVxD>SDf~jf&*abTEO?W(>K8w@td;a{>xf(M(skpfys}f!Z!{8;o^QMVVcFoFH8JWJndQv)JCJn}R*=J<VIH|@JUrjj_MPUENuC2DtPUB8BPG~z|JS`GW$bQZ-Ua%w6|6")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(26+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 26 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B6
