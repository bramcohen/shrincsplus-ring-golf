import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨64,15,1,84937601335907991607772120,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~%Xs8(+&10s7]h%~2ZZ63xE*ml;W<~lrl@.M[>yU'Y~-e0t;.x3Q'A7l~<P>DN+{'dgJIC~)#`RV*`xc#':/~.878HG1M?G7~/zb?J9]Jm~)zH'D|,"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "%k5T}p[)2D&'5c2FPu4'?de=ue1f6~`?]?K1@JJ?&i'e}.>2>tw'58VI2A~$`C%T%(fM3s,F3N;DeExg9cgdy9$~$4mZ;vG]TqUa;KlW#W`cAfhI5^e~JhF>0Uc-a57t-.k|{@&Hh<3x`~,H]3gLaE,=Te,G23RuJ8#'uF~$W$_L};S7j6=Gl?O3GK8aL]~4^#tI9K,D?udeUKG}$SU/~$_eExt`$p2vq'J+],mXj~-l>#uubYaH;B-(a0_H~XQOf<l63+Gx0#u@a~%5y1SHxIsv]TG6x~~~~"
def low0 : List Nat := eval% b90List "&@O+^T--Dx#<_@~~~~)Pn$wvy>`E{1)n~)th_}Gmhh)i7Op~?)BD4?7z`S((Y~'4k3}Cx('t}0f8~$DYttY^|NLA,b9~,1[oo1lXZ#zL`~~~~~~"
def wild1 : List Nat := eval% b90List "+6Ni[srJd`]X[d&D1wjd~.AV'qws5r;&FjDXw<i0l~)zW@q?Q-e61{bCY$x|6n~%PK'(0Aa(ZaKhO$nnvmU~Wf)?JF1I^N81f585RZ6~+GtC5,C?|615rZ,xKkd~wkeXlf=s}QPveiAD1c~)F0HW,`wJB@SS@G4@a~?qbEX{FkK4[?HA'00~p#G.oV$FCxbLsV-k~xWga1>QI^AD[FR)~'86$t4Rmg_,_=3~0bdb9xEZK7o#~A+g|*D?A@E~K<dz$y3D~;m%ZRU"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
