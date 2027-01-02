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
def kept4 : List Nat := eval% b90List "6S-5bc{.k0[BCfuAr_vslK,~%ki+Rmy#eg^0qHl-$gwd_F(~+:w&|5eu>eoTiYcwsLuU}d~(lzI#p9N^6N#R##?,3j+E~%)+{:`dHB59aC:MHQ}.9~L^b;,I92D|nuqblw_<~)NcnQ?rzpN(@gQ@x}~fm.;L;0E{<^c@A$~'usXQ2}CKB4wfj~~~~~~~~~~"
def low4 : List Nat := eval% b90List "H@zS/OHpn8NcWq~KJAK%lZ:,lu..x~A2/7_4#?}A8$4d~8i/`}Ju5xZC]9Z~7AOmf7ix|5R/qz~1,Uw#E6_cJ&S]7~)a,l{4h_2T4?I[~$92}}0heOb>@u$~W0duy%>c;0=J~&A{oXh5}hnK~~~~~~~~~"
def wild5 : List Nat := eval% b90List "&kK6&4Mm)6g=0YQOn~r;'+DE%s`>,,:|/1~'%'M*X@?yl)L?Wrz~0D:b&yVW0%HU,4t~$[$TDN1j8g<Ee0q~A2;2ww>^=Y)4d[~+3;>$K%*R9n&Pe~$Awz:eHLd*x7%,~yrvK+9:tqhdp~sUjHkmy.1KL~mxXG.S'7Ta~)0{lh:SR6~G5@b#0<~$oI?bl~)Ffk~3H~%~%~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
