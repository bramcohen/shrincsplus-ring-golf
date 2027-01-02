import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨64,19,1719,519285224570545157224967746,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "&VVR4ulrega#>Q~(<ndZRPSl:=oV3~&.+x)1?+xC#h)K~$/b)uw>E2;BdKS~=PL=$]=BJi{`B~;G<xYr5X//HfH_~&0<rpi%p*uueCC~AE(7{`xoVc^el~(R7ZYd;ee0J{3<~A0ev);<vEp7:>~$RtOD=5Fd^Ou<u~%L?{aGl|ao{TC3~+Tp7v$fE/[/5|O~HMSY+dPww1s8~$FF4X^bsYV$~&]m33bzXl~*0z8E=j~,t(dy~+Y`~'"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "(46#1|4MU|%Xoo/oS9ZKK:l9tC(lO~$H=FO@YuudWAO]Pa2FnPmq1Cj|f#?~&vqI0{2y#@vJ55AoumyIjt)uersA~&Q|5vobM2C#g]a9(uY.[@2onV*}~$b9rc29N6Q#nWxUX`?7E?N]&7[~Sb%V5,8I^S@'}?y]DAkX?qI9~/$j`#b+3K+cb28&ATz2+e}v~$y^#N`8o.Kl9l?DpgR:54q~<9mML+NL7^WS7g,)57iT~%d_U0/){7XajMdhXCmN~9uBeoEU(Ar4}R((^z~$ZGT2g9bpPW1%*vs~~~~~~~~"
def low0 : List Nat := eval% b90List "GQU/Y6?5x##qTR~;`rVhU(>g'Mk7p~L7<UOJq>a><:b@~$QV<ES6aKQaLKL[~1mmM}A;(HqpA6X~Rr#LA>})t^8RO.~.'^%NikjA//Upr~MN$p8jIY4?JZz_~AH*+,f(I3?a&m]~UT:{3l;<]OIgE~~~~~~~~~~"
def wild1 : List Nat := eval% b90List "&*B>b$?HM$zN$DERTuxJ5~';`D;:K_$Ze78G&@JXC[%~%[gAN%l^M.rpvuh5qo7Ud~yA7HQYCp2z#7Pj3$*uYi~7iysB>AQ}_&Fp_%kKe1l~&2?PUYhxH=AD}gME:}Pj~C6i)FXDoR@3=Fm&po<5~%FDX>a|{WHnHF$x^UjZ~.c@6|8Fal%Hy6Ir#X{~@+aZa}50Vm*y2CPOp~C^9{xz%1|An8cd||~%hS._VqP&eXj7t@~5+$ECm+5b_w{/~y&CMLM9/h/U~&^#WqL>Vhl~.ixn|(in~;^+X5j~H9Qu~Fa~%"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
