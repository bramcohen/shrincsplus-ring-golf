import Uniform2754ChainWarmProofTraceStream16Q18S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "$V5B6Q%K)((UB6CF$S0d?.{W]<]~7Bq)(<6Ehm}g=jg4g_l.pv_I[B~]2lnpdd+:&sIp.:S5fa4(;g*C~L$efA;5,rpbKF]ifE8@P?W_L~2Snj_o9yKNj*U$,8Vdw%8(7~&A^sj'xS:`'Ue@=F{Y9]#K~SIcQuYL7uJ.H22r4;#}&~(X3<94Y}KS/3{gSC@C,~PS,X47WD;YFnZ_L75~%wsWDn<,v#,}R;BW~~~~~~~~~"
def low2 : List Nat := eval% b90List "I81jd#_Z:1j<Gy~E'giKq8'4#Cea_~>Q{Q<y]TJ'SQ`N~=p?'J2`M19i7'l~;qL=`3tZyJK?b2~2r'=UM`G^u`Fmd~1Y[,N|#2VZh<iM~*h.M#.53rD&vF:~&S?WL,f|4|;iqN~$'UL|PE8*Jnn^w~~~~~~~~~"
def wild3 : List Nat := eval% b90List "$S@fHnM=E>`eIY<#?u0i~bv`V*yiJv2BUts[?fEE~)0zKXUl,oOr]KYY}sz=~]$WJ.C;D@]&QoMfk(@~+[s_KcHx*PSHyF:Q|a~$/e0]DHIM&:^jbb%9H~,Ipt;&bSr(,MDe,Jr~Z@bojqkDu|EX7nGA~%@r[m[>.PZ/GoIP$~(6+W5#/V?m@$RuJ~'|)kc'4}WJthf5~HQ*hzd'fA$?[~%D2pWPQKNDJ~.U|;GLOo(~G|>Q2JC~$$<G's~$iAQ~$x~%"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
