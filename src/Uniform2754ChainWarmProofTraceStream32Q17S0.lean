import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨32,17,1,6049611941341120408428180,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~)sh_rohgQmR/S~=z^?V}g%Ov8+~$Xk|*03}lOEw9~$Y:b%?c|s.0CC~2w(p@u=Of4I1~S#7UD;v=3[~$&BDohNRe~z85nVY"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "/@y{.2Ql_2^[S,.)?kgKhunk16<%^~'%2B.0^,9?,K[Fh=vOJnQa2DoXVy}~2o)pt(y@Ii('7;F7jquH<2^(iROH~9Hq,HSRPN3YLbBvv_wclP(TO?Sm~5AhifixTq4=IPzmu`NOW$7pPLV~,D?T$<`V&&7W.icZGKJMmfX#:~&`iY/<&sv/J_[|xYoEK#N7aQ~$+?+P3o'$S(AhG&TTHw4W>Q~:UVFO:uebG^vU%N3^rIh4~'.}sreB<1W{gmmsQ,|2U~Y06h[D2%:]G*O61v_K~))gYD*FB.lcj<5$F;~T@Lei]K.ssQ:Ug*~&=k/;yl@At:K75~~~~"
def low0 : List Nat := eval% b90List "~~~~~P^ni?1*Y5D4@#~F+y5xLLDmm5WA~?7dNi|ng,$sz}~?dsgAgv=Ct<H0~%wPtt2yp|Iim.~~~~~~~~"
def wild1 : List Nat := eval% b90List "C,rliqtXy|_Xskr0EiCF~U0(DCgfPWq=1u'uVI653~F]?/68FfdfYo.jTTgKT[~2C_Xi`>y7n,7}g'Zlv+N~&sIS))d[3cqJd?frmYqc~dj#%2mCe/zuiuI>j5:2~+2%P=Vt[2M8'c85/$0N~dM*E.:#V0M@d[6NpYH~&Y%dE_BNh$1|M{&txT~.Bfwt[2>rz)$;.|3.~06Z`7_OF(q]?TkQt~i{UA>5p^SEl5ch~&Dmi^>05v8gQ[~/(rHc`(|S5'~>XkE$.t>4~P0g.+aa~Q;R_@~9Zw"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
