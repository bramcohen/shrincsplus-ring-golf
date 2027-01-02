import Uniform2754ChainWarmProofTraceStream32Q18S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "<|'ToP@{o)_mB=vPIVKWx`U~&WC#>.*1{0/lD(qO1IM/+q#~.L6+@PLx>|TWAs8^)L'}=0~*;^K`MXlphVs<d0a5/,4W~%UUXlRF#[=fhM?nhG&s,~VDP%n)ZtNC;2k`X#&E~*h7+).UJR}_Nua.[%~s/3&dq@@UispFJQ~(a=YQvG|QSBU=x~~~~~~~~~~"
private def l4 : List Nat := eval% b90List "O3(Ob=NAmZ5#3q~RhRaisrYZnC6iG~FsdTh{%q:++voS~=39s}yxx;()3Vl~;R0t[5gEOZV`f:~4?ekE{&iCT;`MY~*eCu6SNjt+WBcT~$K<B5`iYb$^F`m~_{X1xROj_+;P~&fm]dU|qZel~~~~~~~~~"
private def z5 : List Nat := eval% b90List "'SgXDLSsuW3y,#55x~$&Tiyv)lG)ib;so4`~'hCM,bEf>^Pd]^=x~3]E*QBiPi*3*y%z~$tp17>gu;iu84NG~Fsr(1Mne(,K'6<~,Lv9d7{x&fSRG=~$U=Bk#}pKD|R96~$+,W}B=G,50*u~}{@HAgSei'I~vhmpP8$^Ox~)f&ph7kz?~JdT:7#(~$x|o),~)Zh#~4Y~%~%~%"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
