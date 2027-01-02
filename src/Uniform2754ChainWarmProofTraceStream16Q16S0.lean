import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,16,1,2586557984927882803661983,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~~~$mMR=S)U?wxfs~:rzl6Ze[r0D$~P{?0W7j9r("
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "?x8RyCR>]1<AhIU<9A:So7Us@ukxg~0neufs)%|zxR=0;h^IahXH$Qq+._z~gym1(S|^tAbmT_Pdvy[4JNPua|<c~$l0NSnnnq_x<5CgQs(HsU`2eEzsl~%Uukouj?BC>.OhR^IdUyCtK(4:y~%Nl.<FijYc=mXCgZ%;toIapdPL~$h,H?1(zsywjEp[cEU?ltC</:~x_1vjPQRJ`YRC=?4u9d[A'T~FaFj'3*,bMT{S)7>%Jfpwa~/7mfH^REG>RX=o7.R:EIZ~%oG3p<+W{:<60+I7>h^#~UFkOFdP]ytw^OgSTz(~*C(5Yc+08TI]/>S;x~lZ?3&[m5bNp(UR?~(Ik'zdj|fY1*/v~~"
def low0 : List Nat := eval% b90List "~~~~~~~~$i4Ns%yF,Nv=D~IbNpSGC8/zSZ~~~~~~~"
def wild1 : List Nat := eval% b90List ":BhDb4D@WOeai)xk6uMo~EYuk9`]UAPXZ}Mk/Ww$v~:TWbU+Y}{UVz$7#4)^`e~+tA>rA0#^&j|1XH,,d(]~%=13Kg{:KF<U[SbJVR_|~GJvvXU^c$($d>@]z}u7~'9Z>3yBo%_[;FEgmiUG~BN1O5>xtzc0Q>hFEuB~$VbvxsD3/V7agoDvMC~'(ICH,kt`Xop{SE#M~'Ak0Y/H^m|gDuElU~5Ti|/emB]U:5+=~Y=Xu$atE@XP|~$@hE(.Z0*bY~%$,1G'#Gi~$sv12^4~n:Lb"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
