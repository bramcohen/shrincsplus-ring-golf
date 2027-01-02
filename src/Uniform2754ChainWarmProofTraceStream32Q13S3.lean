import Uniform2754ChainWarmProofTraceStream32Q13S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "$#p/'>2U2xvvit/Ac>%x[S*b1~/Ca4uJh]3ACq+&x|;sV7J>:A~B:bf6PF;GmS%y&ieZ`4Qm'K~3dKK82zapi#t[]2mn(Vx?>~&vY[{SShzn?,WnU&7P/*_~X;Hp/HCsSg`zYC5c/jl~(5Bu<WMEHlPVOUctdf~CzH94Bn8S];vt+L'~$V6{}QUay]qtT74~~~~~"
private def l3 : List Nat := eval% b90List "(FN_y9MYr:5;ih~(<qqg/KlbxdBW1~&u;hQ#J*bq<Dlo~&'JYm(|+A*Hhl[~&=Bs`=C&v?d+X1~%)6/ZhY5LF0I2<~$9=w@XOef}2UVr~QglRi?5}T'aqv~%mp(hYnDXV=p(~@$]0l>:qrQh~~~~"
private def z4 : List Nat := eval% b90List "+@>8x1dmg}04T')}q~%.f#.5zA/HO_NYRV:~.n%at[Q>6zw;Y=Q.~V]bIL=Q?_eoIg,_~)k[D0{$+Q,`fp+^~uF5Iavppqz[*{=~+UGN*Q(UoA,f3q~|n1J+#Z5%Arxc~'ZF?tZ29WieUt~'=)`CS`>s9>y~&bC7+Cj)a;o~.OY]cw4{[~5l'e12)~1_P3c"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
