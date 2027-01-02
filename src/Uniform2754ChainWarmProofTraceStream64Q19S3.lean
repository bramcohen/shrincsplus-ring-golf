import Uniform2754ChainWarmProofTraceStream64Q19S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "`uIeUy4Vdy'.G(]sLbM,GD^M~+pxWLI/.T0pS1P(gqz1rKM@R~=T6Njq18s-HS;O-MlQ-_C<v~6dpFU/;;+mP,D;W}yQA9<2~*O#0,]I7@56d^W{HV_Ske~$l)^r?a#3Y[=hIUZ&eqC~><i@Z0Qr%*:3r/gG@T~&G2gG.Mq7atjdeUH9~>vHo3E`QN*vrB)'~~~~~~~~~~~"
def low3 : List Nat := eval% b90List "8GH<lPy4]7[z?+a~7-nU[Z+BAtMAhGa~6Qc+cO@}--J|*}b~5)k$d10aI<9]YU'~-lTVT#u@E]qPn{T~+U=&P]k*-'NIFKC~(%8V][&a5O+LS0t~$A*C{D/nz_n<yd]~%lI{[b6Cb#*V{,~4X4^wm{,jS*n~~~~~~~~~~"
def wild4 : List Nat := eval% b90List ",i@3/v9noaV{Z/O9.e~%W:C=TvgS4+$x?d:FB~0w:<U*.EU{2)B=`l}~d|{yvNScRxd&e0>b~+:IzE'ful?YGP:86~$0<SF-upMjka)y@b~0slqf/S?ils%fH2~$uh_a>0fgZ'#IzQ~($]fs_@F>IH.$B~(5WhH0{GmZf+]~'t(urd4t@IN^~L$+<qHZ#$>~&'IniY&;6~33i)(op~gA$gK~%Ew7~(`~%~%~%"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
