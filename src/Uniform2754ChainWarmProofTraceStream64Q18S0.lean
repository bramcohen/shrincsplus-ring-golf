import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨64,18,16,303546076560533031818327804,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "4zy4L=YubZPh$~=+oD$<tVk1AAW~2lJ`S>HbU]L_j~(E`t6{#@#oEl#~$D7Tpv&E4g=z|~%PHM&/}wUv[tXZ~AnZyf6ldpc)[u~/hFGer&KfB'4n.~s_l/GBF?8?KLm~+1B]UN]YsIgM0C~@},p<+V1{W}45~_0R2Bhv7?LcrI~&1?0$g(=va$En'~/Q}[D:'/TFA<~DN?89j{)z=~i4h>C}Lg~$/KiW`=~$&`y]~LA"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "'naBdr]xcCqVPyZJ2&;,U|+lbr_pl~$<QTn0i&B*oilx)]Tne[O*WdK{mrR~&LFk'*%ylsE3Sfbjzny9<y91rBg]~%xZcuxEfD86j,jd^o8H@YVF_&MA~$A,B`_{Q$HWdLMwU;<rj*2}Vy^~G&Z30m[Av(YHcCWv_Fqn]9@:~*Ro8Bpv*$O&paZ)|QY1gPxD~$8S<vl.`NE4Kh.s$9&a]Vt~2%6_;%*eP4lmc_Fe94#R~$J.S}:*4/A<|gdt/)Nu~.E)1n*sP?$a/b4$Ib~aE7x8{T1lMa)a<A~~~~~~~"
def low0 : List Nat := eval% b90List "<0qXsDC6(}x=U;~@^|dbC7)Gd5=|m~qqh>|`}b1>)Y5}~2Dwznx9?vR)&+&~?RaCuj8r>EkE}M~E8;Wu)liFG,xQ4~20'fkd@6`j?1z0~+pjs[tc>8ex$6=~5G;0Z'wn/kb+3`~,:Ln2T:W@3m51N~~~~~~~~~"
def wild1 : List Nat := eval% b90List "$P9Ivl8Y?IqZ6]$(/XA$.~%)=$NyziSCc46TM^|.D3T~$<F/EyX+5F>o})ZuCE&G9~LsD7^$FjGcyykmoBei^i~,Wc>MQ#I*=JnG7u=XAJD~$S7vS'@M$wc6&Rd($I(c~3,M<'lWmUJ1[5(EpTjV~$1ed#$g|;#D:'[w})V)~(37kc}B5J=OI'7uk&u~1U)JBN^[QU%,*Bi?|~33at0OMWL;9ONh+5~$43{&*7gDXV}jB$~)Jcw[55u_CjjR~?92p<2.YV1X~|qwF:J]@Z~%Bnb}V3]~&rt[@#~&{aq~$w"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
