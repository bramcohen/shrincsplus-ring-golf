import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,19,1,15069632479549591020380023,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~B]Ne@.Hv5$b_R~$/&aOS/^Ya2,R~%X/yzInO%Bc6D~Y;;EX<uTs+='+~'p,{Se3qkgJe~>KAH*=S|cn~$*j2$OTd5~$nnuvG6"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "=?`[,HOWUD/2VbUdaLFQrNNuc[xiC~/v|9o8?J0c/(y<+LN/>(Jh{pAhx{U~p^oGn_ER>[EnZp-66mo-wY'.@:%g~%HY@am%E0((3upDA[FP_J+3$OK=9~'5Y{k;18I#|MAiS@W+:-p%_*<OG~(+ozB5&7p/l1?v(PQh+`.qEEZj~'Yg}Om>.pO(l?M;cn7{d[Mjbc~&7qr?|PA?*[Vc.pu%'Z6ro.*~$l'b)%c0`siX3]GW/29cH^9~lfxA+oNT^e^EvoFftS0ZU~=PO9)9+mu2qA)C$vFoI6~*q&k5]f?y/Ma&H[aCuR~$t#zCPEcc;|_n]:b2P~Cu`?B&+lR6^rj{Ao~((&[W$:]Nh;G.*}~~~~~"
def low0 : List Nat := eval% b90List "~~~~~~mdPN/sz;6Q&VF~tc5AeEmk}Ggp:~SDe{31*5,z:lZ~*1Biw[486L<%+~~~~~~~~~~"
def wild1 : List Nat := eval% b90List "%+{.W^/=1/06RornQ697@~&/{FS'E`]dS6JmlCeKW6H~%,7S=W,yb3'%Ax1shy{23~nL`gL1eM*kk(emn%:KL4~6+RrO|>,oQ2lg9PN>Od&~&@iJ]J2_?<dDczRG}k>&~Fw]Lm#T;wrFuK'D#_|0~%uU)udBTqj[o3[Y9zzY~0R+Ik>RVX1Q}`wdoaa~FY2@{Upb}L-2zvsjZ~I|c]`rKkJND;K`Zz~%[`Dy`;8MM#we,1~/iM-_Ay3.^]eb~TC,mLcv6^:h~$_yDCb3Y<)~&td+*b,8~)j$7hY~+:f_~)@~%"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
