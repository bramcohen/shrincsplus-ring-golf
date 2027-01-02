import Uniform2754ChainWarmProofTraceStream32Q18S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "&EGxc2MO9'I2dc?J1:gh$Nek7Q$K~Sco8j/:%rB1i8gEq*4.V#i=T`+U~$CZaeJm3DjV?AnmMjqQ8^b84}Kg~o'Fm?IJ4)1`xGase@e2/%{yBb~;3sU)wgYm2WmaR]m<jPGS0kO~'Wj[G&7bLXw)DTb?W1=h,JY~]90`(>p9V,kN^NxwmMyXE~(dx_fs?mkN4[[7b2+.ih~KGR}NV$2(|hX/T=#5%~%;s8*I_Vu/Id1qU|h~~~~~~~~~"
def low1 : List Nat := eval% b90List "4tO,G7L.T69at^~8yFLyn4#@fQwcc~;Ka4GkGx$QCb<7~8^k}7bh=x[iRQB~2|MbVe,Pa7)`G;~2VNqsB:Nl;8$/>~0EutS#m=dFVL{G~+(nq=WwvWO>;X4~&d{rIadVUGHt'E~aslSuGaNQZmtX~~~~~~~~~"
def wild2 : List Nat := eval% b90List "1qm61MU]AWF61#>{4}H3~.PN}Nk1*[Z+AT[9aD@TF~&`Vt[Fc)se2q{}Lcb77N~$$kKX>z[mJHxVc;c:qJa~5hk>WCm3(PSVavo1Z%5~%GJ8F7F=#qx3.J4)zbI~8'cvg}z<@_=Kype`mt~$>gSZN*kB]WTqE<l=Z~'zINHCX?JSIpVBK2Q~/,$>[U^5IOTuYG%*~.^}P+}J7h$&5U&b~rP)}`%HsvNvm$~'{d/`kvpfloD~:*.9=TX];9~o`+_5cVN~%*zT,rI~&Zhz2~&s[~&"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
