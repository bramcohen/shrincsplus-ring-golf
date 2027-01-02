import Uniform2754ChainWarmProofTraceStream16Q11S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "0j'EwgD:m(NZ`,pjissrC0;~$_+B4lvmKx;$F?Xb<SYI,xx~'<X%4k9Uky7T1rBkA(sHWD~$qR3^w<7IX[0Fxj%:HTYm~D^2e3RO^C4,-K]U4l@y~&wYyp)26GA&#uvgUUZ~=?xCF^$_8t9y#WTa~$=KKpESfSM@}.e*~&'-h@BOiWfm?(~~~"
def low4 : List Nat := eval% b90List "w-ddp/z|,V%EW~wK8[0ejXSaYcG~m931p{<b.C7MI~]CoeMk)C*v8/5~Rk<kAZXXSsNSf~8}Qw0E^y5O&,^~/b2I`r:w`*U7d~%>6e6t,RwK79k~<Pw+$)inP.Q~R.|[1nfW{~~"
def wild5 : List Nat := eval% b90List "8Ish;joiRE;1`Sm~'='&0<%+6^AOGhR~5B4z9/ZBaOO@e=~$6a/v/=)OZ<VD@~Xr%-bzz6&wwSR~9j5_J5dwRr+ti~/hh{7||Hll%eW~%>^&6zHOF`X4U~>/W-.e9WZuU~'1#-9z+iEy~&DLbje8:p~&@b&eb`"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
