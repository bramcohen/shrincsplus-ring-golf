import Uniform2754ChainWarmProofTraceStream64Q11S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "kV]'(DSnkF)umf'DM#h@rD~+SlGr0l&vq6DdSE39:=h^X~8}nH&;TblDT[`Qd1W1Y,@~,NN`k&VPK^s]]@eupBq:~$t,c0?FFMkI3O><MhP2~6dL=%|wRRXEgLKdvV~$L%FVlL*B(M,j}^'~'g>M>)]7_D8KT[~~~~"
def low4 : List Nat := eval% b90List "icdYkEbd`_kQgy~h*_PU;FT,z`rs@~m;>Rq>+w;44qo-~Rw7fQsO)cmT17K~>)aE=:5@cN=RW=~/C;_qTiD#?b|^5~&>PO]t79#+LmBw~O4U{E5ME^Ce'~$J6=:%{^fph~%^7B.&#Y}~~"
def wild5 : List Nat := eval% b90List "%IZ*C%cD{8$CD:0~$1Iw^^B2jk3eZi?~olew'(+b|%03PN~S'R;qp%qsv&s]`~>*At*9%{EnNN4'~/C@D5^`Vso_o5q~&>Ps@=pDMWZLw>~O6guF->$Ayb,~$RV#,W)GndR~8:II&A;P<~4<Am0vV'~4(C)`6"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
