import Uniform2754ChainWarmProofTraceStream64Q13S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "5#fa*3CM/DdUM:v&{%W)O3}W~%9yq%Eo])>r|fo@uXU;$V&qL~)&I={ob{j@<Iq5J<p=R/&<y~&-*{herG(NcfD.y}0|t==z~i5.HAh3<Si`*e=.I0K>_~-<-@-%QCwvmiso*[PEU~$$+^TG9rWnS(d-LHwm~)83x@VAq_M@O5rjE~<VWJ{$-7UT}M;m~~~~~"
def low3 : List Nat := eval% b90List "$RGC4a)xd7vgiUh~$fAK9t]{-S*=Ym{~$SUz;`o[0r0jhCT~$%1?OQ7C`HEAt8p~tj0#-PgU$7--}6~KZWDOVGc]t1of*~5CQj[3*y1@vIOC~&zu/?)E(*P&<k?~%,L88^RF8sq2l~)?j}[o-VduZ~~~~"
def wild4 : List Nat := eval% b90List "%59o;{I}NX?,aoT^z~RfB%b.3_h_IoZM_9~%ZwC[[z<7C]h;0`a~/>j*#WYp*Qmq9dP~%CuRe;8}k@+9GoA~]lDf{6^8;|%-mN~6{%jjA$(c2hzI<~')8`M*i;OcUekK~%P<;$WQr7K,WE~zPSo{B_+9Ko~oIBFZHG^z2~%J,QcG,1=~'6m&NdG~&>gpt"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
