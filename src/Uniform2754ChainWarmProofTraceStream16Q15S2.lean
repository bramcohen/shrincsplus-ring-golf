import Uniform2754ChainWarmProofTraceStream16Q15S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "z<*Cv$arw7pcoEU.0g#X|kOA:_~.|'65&o;fX0COFNfaF0C+Q=%`F~B(jAo=PBZ7{=Y%mZ(]_Zt.1AM~5{TL[=hJSUe(,qtEQk%QMS&w~(@6(_1d;|Uk5ZCL6gChOQk,~{A9cUAxC8%m<55l1,H.lS~.e8w1sT8LsMo@sWEv?l:~z#;sc'uy=.60gN<9Nr~(Wh451OLpM},C1[NX~;MBc+q<}/fQS/%?~~~~~~"
def low2 : List Nat := eval% b90List ")%b_(owj_(HA=$~)0upe;?4Zg5{9>~'bfMaPmbd]og0u~&J}e$jTDrfs)G_~'E/U'3Z#2QmD?S~&$1LO`DTbU<iM]~$k=jw[<J0kgY];~$3OCSiQ^A];KEZ~eFC{l_jG|{Rf|~+Gnp)</%gP{x`~~~~~~"
def wild3 : List Nat := eval% b90List "+uad:oxE:%H'_pm}BXV~'#5Mi`|3@oX&xviR&a2~F0J:#7`<Nc;TR'SoAU~&FSp_Yz?n&J{S/R^,+~RCt5ccV<,`x|08)%^~)*?'+Jr){d`F.GyAd~VZXx?4C;vuKTC1jn~&<B5F4%$k1eS+Fu>~0K?OF&3LV<kJ]Z?~?d_v@fyVp{]K9k~>#m[8|v78bWpo~$DCO9??WR(nB~'UvOKRJ}[)~.C{8NAdj~2@p#)q~,,az"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
