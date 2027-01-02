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
def mask : Nat := eval% MaskColumns.decMask "11+/1+9P+R+O/+8''44/2/)/))11+:''P)+'P++''O8$T$R9$*33.+.9&P;&..&'.&9+8)+'9.;&8O&'.&S:%%Q.OgQ&%%O+8/++'8P9R')'8$$//)#/*)**++''+'8$P*'$'$Q8$8(P$P((''$Q##44/2/)/))P:O//)#/))*)552#2#9//))/)9P#)*)**P8S**O*##))P#P33.9&8V..&;%P$.O%Q&P&Q%&8%O&9%8$..&%P$$&&%O$%(#11+)1'9P'R++'*+O$$)/*#)**##11''+''$$++'#'$$(Q$Q(''$(P##P8(P..&&.&8%T%%&.%%&%8$..&$P$Q9%8O%$&%%((&&%90(#P(&(%gO((%((h3.'h%&g.jP&$.$%$$'+$#'($##i.%%$$O$#&($##O%$&$Pg$#%#(j#$#9..&&lT8%$&g((P#&m&g((&&%h(gO$gS(m#g"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(26+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 26 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B4
