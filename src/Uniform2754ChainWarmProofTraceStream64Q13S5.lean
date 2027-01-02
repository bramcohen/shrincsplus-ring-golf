import Uniform2754ChainWarmProofTraceStream64Q13S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "1,LL<6mv#ZK6$OV2Sdsp<~$_w0LxpwDZ0B2[K)Av>.8~'I|{KDWB;2('P9|Na<2R~%:Ov+2w>U@RIe$:i0l6~ToU,rE'HG4_]o8W)z~*0kY|z#fp>7qi$X+~Z@SN+*U7utf?'s~~~~~~~"
def low5 : List Nat := eval% b90List "$Lvsq%lyA{A'q))~$3&t_/ni%1>W(n.~q#D#{@yhj*{iP7~bS$x++)Zt;TA^D~={oGg1{#i[b)A%~*t@jnX(vWo09dc~'{>wN;GJ_@M(F~AoMN_W*mroJ~$J*A][^=NU~'6o91U8^~~~~"
def wild6 : List Nat := eval% b90List "$o|HoUp9u<jpZz@~$CQG;2?Y+`+]LJ|~rno2=[i)1/A7@o~b],ILBy|X>QQ(G~=|0i5MN9;GF|=L~*tAJ2pq,'U6VRz~'{@OmWc,GaitO~Aun&P]F`Y|)~$bAVVwvfX/~[T`^.sCe~SgMRpMt~$R]e0R~%WwO~%#"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
