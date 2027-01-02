import Uniform2754ChainWarmProofTraceStream16Q16S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List ")ln??t#ASe>=Oyu1,8njc#+tP~y2?#hMj0$i.hHAKNFs42ePWe~%fA_8$C}n@]nU,gItUqNORr}~$mfy17zO^]JJL,3p*x;bqh+~YEKwBHJ(%i@XZ%;1gSg0w~.6n71B,tdEjE;r<8c&wK~$W|Kf,S_%?[bt>^KPB_~1_QTlxZ=Lr8T'L]7&~$-suu`)Xn+xvU,en~(LMC*Cg<N{vz{]~~~~~~~"
def low3 : List Nat := eval% b90List "+Bd6%Bzrv#mE$k~+;*<K'6w*=X@e]~+]2dxu`Sr@ejMD~(t`ax74Cw)[?{]~'qfG00yw5slbRp~&c;T`}><Em)Ylc~&:MM>gpWHljG*D~$3cqqe*6GeH87q~G-$rmdQO|i9Db~AG6'L[<'DC6%~~~~~~~"
def wild4 : List Nat := eval% b90List "-8]`alxr/GAaos=['3~%iRy8y})Z|[{xMvy^r~2:xK'=<81U1hGTJ_u~q}<:;e'h(|@G$dJS~-I{WHRm;S2,qFN{G~$C1J[l0&,IQ&E+s;~.KZR}EyMAOLx9-&~g^*o)Q|-hjx/u@~&8T+>6|Y8A2Ajm~)e0@s9e(8ExWr~)-^.gl`/2Az}~EqVe$gN2P%~$^G=U`/wd~(*g9{eu~-g>nr~0wm~-"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
