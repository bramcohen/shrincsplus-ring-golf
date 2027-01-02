import Uniform2754ChainWarmProofTraceStream32Q13S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "$#p/'>2U2xvvit/Ac>%x[S*b1~/Ca4uJh]3ACq+&x|;sV7J>:A~B:bf6PF;GmS%y&ieZ`4Qm'K~3dKK82zapi#t[]2mn(Vx?>~&vY[{SShzn?,WnU&7P/*_~X;Hp/HCsSg`zYC5c/jl~(5Bu<WMEHlPVOUctdf~CzH94Bn8S];vt+L'~$V6{}QUay]qtT74~~~~~"
def low3 : List Nat := eval% b90List "(FN_y9MYr:5;ih~(<qqg/KlbxdBW1~&u;hQ#J*bq<Dlo~&'JYm(|+A*Hhl[~&=Bs`=C&v?d+X1~%)6/ZhY5LF0I2<~$9=w@XOef}2UVr~QglRi?5}T'aqv~%mp(hYnDXV=p(~@$]0l>:qrQh~~~~"
def wild4 : List Nat := eval% b90List "+@>8x1dmg}04T')}q~%.f#.5zA/HO_NYRV:~.n%at[Q>6zw;Y=Q.~V]bIL=Q?_eoIg,_~)k[D0{$+Q,`fp+^~uF5Iavppqz[*{=~+UGN*Q(UoA,f3q~|n1J+#Z5%Arxc~'ZF?tZ29WieUt~'=)`CS`>s9>y~&bC7+Cj)a;o~.OY]cw4{[~5l'e12)~1_P3c"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
