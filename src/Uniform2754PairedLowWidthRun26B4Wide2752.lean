import ShrinkWidthRows2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun26B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun26B5.result
def raw := trimStage Profile28B7.data 26 9 4 source
def mask : Nat := (eval% MaskColumns.widthMask "l+2mW$E-W(=Ya(4I(kh|W?DnJX~&ol1`uf<G4m;V4ok5$6;5?Rj+&ahMb_pL9ydmSHc?l%YaA6zqf)=IuDFoZeIyn#cYGwTTg(XG44*A^9sD9w?x~(9P{??Jr9Pza<&=KwJha-M#&7+JdFI@NQu0nKf~J=eKo~LtWCvG_#w8Bv=$NSnB>wCuCE8F6^q=yhw3t4EtyA%@n^aqV?3h2-Lj)XXF+V%a+$*q_qU(P>^ZudKf5Y2Ge1sv4dUbBK*_iydW}6CJ>Hn2PFV<ws;rfLXyF7sIFs4;8f%-)R=bVi6Mo9MnnFQRaI(jLMykig2nCzb%y$3TKN6CNR};QJYH}%9{eCfzZU~Xd;-l)mrOT)FO<N@xU?MvXQ8k9UC@hZ@T^{pG<f<TPFbiD~V!R3BLeda-$wgR`7QNy`PJsrk<jr08Nq&<_CPZ*fS;wo%{CzQ8Aw`go)^Nhyy@>yEo4#NwyBd4J(6!S0v1l;X{6rm@K4=dbytDO")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(26+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 26 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B4
