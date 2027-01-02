import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,15,1,1615475705646789592847409,Cube16B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~~~~&g}R/4mJi'nEN~$JE(L?ijE1WD"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "=G?;Make^SoZw1RS9#A;}g)'];@+6~/D6O'LLN:IO@nY4pJ_pTV+oOt@|ru~]kW%|H|X*5[AzTDoE2mHdwFSyhpb~$Jjf|;#q1Sn@N<,]4`GY]5UoAgX7~$t}&]4=a?%BiE{<s{$O8rCi%d}L~$b^mHZrU3{t.F_9&b|+XPl)0bc~$+(G+9qjtAhpyy,)w88c}p_F)~Rs}H)Z8I1Mwhs/Eqg)Kf4gm~5>OP*za#+L(vq_i%Xq^mek~'u?UM81}fG#4{AUxjMv;A~$(V?fs/T1tUqQ`8ML=&e~3J6,9M#mzBNqU98Ym'~$oRtG8r3=dfR&5weI~1JPtR@J]`X|Eueu~]r*Ud;32=9hl.~"
private def l0 : List Nat := eval% b90List "~~~~~~~~~&+2rs8x+pbLuL~~~~~~"
private def z1 : List Nat := eval% b90List "+kxAKIAOe}E9K)4DCF@>~1:Ew.LZ>dHNUw2/KMNhN~+u//kVF9CCNgZ+cAY61]~&QWxtci{EK7fWI9TSpO#~u:w#ttYUHW:T]&[B@?p~1}[}f}<eC}qvGxcA7hY~$a$|SuN25,,.DLF.2Zm~0$%gbx0IRzG_CKkTY`~Zz}B.kW6>1;##TNAC~$Xoz(t$6FAgq7o]&5~$bZ0vvT#?)n{QxA6~(i4u:miaSm@hlu~21RtpE|6L(?>~;ci8uxi+J^~<?8Y}&bT~/S6oHQ"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
