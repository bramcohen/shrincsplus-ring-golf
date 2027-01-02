import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,16,1,2586557984927882803661983,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~~~$Wk?'uzJsn@qt~77eQ|Fo|N&sb~K`)s+2zHdZ"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "7IgxWQOB[OERs#WV2V4N<me_|<[ar~,EFS2^7I(^<Dv):90u.J;lhW|bYf/~TQPTy(qR^{^zJjnF.KzgBzo*qb'A~$@h|QP#5{Yj54[hxn>)O5bSgIvp=~$vChbsl>k*CIN>B-lF{06EL;U:l~$rqhX4qH3+vxjCV{;NsMo1-}GG~$AeY%SZV';*o^I(ur{m-*gd2%~eI'7PT0xx._hF3D)rE3I7|E~>I?Ns*S(zqy/1t]k}^fZ8v~+{iIKIm=+Wt(_C72eByy?~%=H.mxbF;3HfzomWZF2=~Kp3K$F;Wv|z2Whg{c&~)0.u=KmEKf7uT3-Yz~a8_.rv<([>OH?Za~'b5^SGmI}5`)%1~~"
def low0 : List Nat := eval% b90List "~~~~~~~~$T#U#Zbo_AOX|~D@q$9d12=dK<~~~~~~~"
def wild1 : List Nat := eval% b90List "5)J.o}V]$tSkUlr]9yC9~>3#i*A{hUDX``|z[k1Dc~58$%O86_jvg/L72sdDt?~*41LzUAWNQ`$yISkDlc}~$p/DAKWGLD`>6gYv(B,%~?|>B3{Q(]s3s:*p4oS2~&M<]f6#XMIdA6}^o@<0~<51P2P4oJh=ywZGndR~$=nIK|u&>ipQ>B>,yx~&F^O;|BjN_fyxk}@W~&_w0cSuUx$)BMW5I~22lE(er)2i`V+f~R.6x+_]^.'(t~$3O6U76fI'N~$o[U>,[}a~$hjy]HY~joE`"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
