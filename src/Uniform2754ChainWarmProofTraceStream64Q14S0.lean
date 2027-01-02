import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨64,14,1,62889912767650867644102414,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~<wz2V5vE|`0(8~%Lc;79/21/EQ&<~%rT%pQ+Cr;K)dx~$E<$Mtg@Uhk={~$a,2h3Y}42O~y.dTi8pE"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "&P6G[f>@l>.^&Set{n/KdSBb&XQWd~m&KU}IYx[Ns_PQ9oEQYzw)D$YbU<~$wAHuG:B%L}7e)`8cY1eQ5Nt]jL}~$<1GWcIfnrDwAJXLppppmN=%l[f~Iy`x/+ky0(>kjN3<|Ii7#CSgH~++MjNu`Yb&_eq&frAMG`%{@,~$6Slk#Ux4GezVa1lz,|*fiP~/gr&D#[_|56F^`4[a0ca/~zD/L3<r$ckCj2Uyy8*V~(7il?,j}M8Bj;{bTX8~9*[yi#zRP.rY`49c~_T|sDmOa'woJxK~~~"
def low0 : List Nat := eval% b90List "~~~~~~+,KMS0?h:K`6/f~A4m$k<ji_vWF@~%#@YK=yA^{y)Xe~$vUD#b=vT$J69L~~~~~"
def wild1 : List Nat := eval% b90List "&U^Lm5Pe%:BnP*aB57f7~'u[o=OdJyBT[ygr%2zrx~&#oi0_FuNn6#br|TZMq6~$*=n_Sn]tQUZ9r1cJeHt~:Q(nO=[C'>io`YvT.e*~&X8HmVqD6ILY<G&ogyb~G@QRoj(>+izAmqM='r~%bUp2V{3x5Q(EFaT7(~0#hc^r_t*PqKY|gp=~C5d]ss<=Q`(=[s.5~F/?CDU.0wzEiV%#~$D37mU10+P}qrF~&:;vHw^;Q>*A~'ayK;4%7C(~&*MKCR(X"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
