import Uniform2754ChainWarmProofTraceStream64Q15S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "^hjtM<rJ|'}<]Au,'4pzu$j#/Hz~+1>rV^&,>3q{>]Z.s0(YZ`v0h<8~6E%HKa8M4,4}Ir2r$;H1ij'XB.~,MRF>|}({zi/cW;oq?knsgrzX~%K$]'H>v:EGKSQFC3]d#g%?l~F^PTAR};@Y^fI{]Z?8<+o^~&j5=/O6(_d8@|P/[@{gU>~>C5x1qZkNC@MHm69dW7~$Ri$(6$&VwaKZS5EKT~(cGDkHK{tTT_Ft#T~~~~~~"
def low1 : List Nat := eval% b90List "$.dV%b7vMs]&8F'~$Czpj*@Mpsu)FK5~$eFj(2SbgrMU&R+~$WWM_TgMLNdPf+m~$(,vXS`uzv&g{iS~$4VJ=,^PlL+Rq5%~^.<S4<Y5G]nF']~H}nLQj:0<q2c';~=,Aa+oGpSPa^s]~&([|mXqA+$|wI6~~~~~~"
def wild2 : List Nat := eval% b90List "y|/Znnm=|4:rsR<{ONb~Qp|pq??Vn5?j<sEVx87~+'Xll5)sK,BSh<@,TA.~$_a`(Xts9.a{+Ocrl93~?WUAgPX$Y|]huWK4fK~&cLYf*n19}>Wd]@BqJ~BuO(7*1m(1[gQlltz~%#.I[N_4cuq8cQ95m~*ZlfN@QQA3Eob^K@~4{ybN76Xq].ayj5~3zH:NpY7AI9_7[~nk45<pDTg`cE~%g^b@ZU2<NQ~)4xwoDmM6~+OOu7.7~(CSoT"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
