import Uniform2754ChainWarmProofTraceStream64Q16S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "E[$Lhs^8n'Nug[CvM?o1SuH[~'baWnF^N#@$'I%luk)X-a{)%~0BXR)1d?ZsJ6%rpWH}i+bo{~+JIr58Y8He?Q#bzx@Xa+_V~%^h?.=@V63^k=RyZb''=N~QU:[Rxj9WdC[jn>O,r@~)7Awk`1I9H=9VLMZ}8~Y8(KU0FIixM=|zZo~&cY:S0pN'$}V)Pe~~~~~~~~"
def low3 : List Nat := eval% b90List "'xpSjR.8*a=bcS>~(Eh?}sx*|F$F.+q~&}|f_k]ykchLK@Z~%m&1nR]/t8xtC]%~%NDVb*(O>kItfc-~$f7?JQ+0}Qro4J<~r<U*W5f=+chI=|~Bu^qblv^eY:DH<~ANDe8:l{{_ba0~$WV4p$?5qzq`~~~~~~~"
def wild4 : List Nat := eval% b90List "g#XLu@bhi==2SYq$A~3y2WFRpa?dsApH|h}~{J`CdnK5?]{1<M|P~'GJP+-UG(BL{.1a)~Wn0)nr$QSj-w(P`~+;%1TmsV0liFQes~$N9'e8V+HAGiJ)Q~FLjM*oZP_2{^w_~O1KZ|bTth^/gM~CEG2?M2XzZc&~@QP9LfrF_Os~$qk'BbBAjd~*vVQtbj^~;CcptM~VCZG~fJ~%"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
