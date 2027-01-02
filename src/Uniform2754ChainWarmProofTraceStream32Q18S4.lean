import Uniform2754ChainWarmProofTraceStream32Q18S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "<|'ToP@{o)_mB=vPIVKWx`U~&WC#>.*1{0/lD(qO1IM/+q#~.L6+@PLx>|TWAs8^)L'}=0~*;^K`MXlphVs<d0a5/,4W~%UUXlRF#[=fhM?nhG&s,~VDP%n)ZtNC;2k`X#&E~*h7+).UJR}_Nua.[%~s/3&dq@@UispFJQ~(a=YQvG|QSBU=x~~~~~~~~~~"
def low4 : List Nat := eval% b90List "O3(Ob=NAmZ5#3q~RhRaisrYZnC6iG~FsdTh{%q:++voS~=39s}yxx;()3Vl~;R0t[5gEOZV`f:~4?ekE{&iCT;`MY~*eCu6SNjt+WBcT~$K<B5`iYb$^F`m~_{X1xROj_+;P~&fm]dU|qZel~~~~~~~~~"
def wild5 : List Nat := eval% b90List "'SgXDLSsuW3y,#55x~$&Tiyv)lG)ib;so4`~'hCM,bEf>^Pd]^=x~3]E*QBiPi*3*y%z~$tp17>gu;iu84NG~Fsr(1Mne(,K'6<~,Lv9d7{x&fSRG=~$U=Bk#}pKD|R96~$+,W}B=G,50*u~}{@HAgSei'I~vhmpP8$^Ox~)f&ph7kz?~JdT:7#(~$x|o),~)Zh#~4Y~%~%~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
