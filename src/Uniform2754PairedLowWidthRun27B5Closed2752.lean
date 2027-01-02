import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 27 9 5 WidthRun27B6.result
def mask : Nat := (eval% MaskColumns.widthMask "AHfeB0tLWlMI%l&iT0Ih#3BUv`LHn+wJ`|ISS^1BSP5Y6hAaFNezp|r#e3Pz{FIV6Akr3`MxBrMTIvOqbQ`&6V$9t#c3Ue;+=v8*f$K75:G<57Fvk}=@726qlGR#gm~wf5fbWZqDNBr|auHk5v8Hf#kRLt}FE?fzwAQOm&8w1|?WC6aJbVkcTtxI!m&yyQ7&>hV2ZdS(5(~qL)FhyPz)1n~+kc`K2<C9RofQ>JQySRUxILtX2cV7!8V@zy&(6*;EgFTkiPwj@(>NsRHHDPI<e{sQ{DA1ASCMt~&JzQPtXzOXFtF)U!2T")
def result := mkRes 27 mask raw
theorem ok : Ok 27 mask raw := ok_of 27 mask raw (hf := M (M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 1)) (K mask raw 6 1)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B5
