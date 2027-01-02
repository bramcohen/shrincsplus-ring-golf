import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 19 8 8 WidthRun19B9.result
def mask : Nat := (eval% MaskColumns.widthMask "IJ0eqt<edS7x9Jp_OIs?yWYCMY&ElbPP;onC3aPE~s5Bu_J;ooAfDR~{Ey{q?^KymtCTYOct@qp~zXmi;3OqXhR5~mjqPgWFRH{$ha>O>_R)a6f9Ycc{^bU}L%:80^a$CCJ=bQ@e8w(UU*0+vQ=0^L3>")
def result := mkRes 19 mask raw
theorem ok : Ok 19 mask raw := ok_of 19 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B8
