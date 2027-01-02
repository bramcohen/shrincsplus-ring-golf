import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q14
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
def s : Setup := ⟨64,14,1,62889912767650867644102414,Cube64B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~<wz2V5vE|`0(8~%Lc;79/21/EQ&<~%rT%pQ+Cr;K)dx~$E<$Mtg@Uhk={~$a,2h3Y}42O~y.dTi8pE"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "&P6G[f>@l>.^&Set{n/KdSBb&XQWd~m&KU}IYx[Ns_PQ9oEQYzw)D$YbU<~$wAHuG:B%L}7e)`8cY1eQ5Nt]jL}~$<1GWcIfnrDwAJXLppppmN=%l[f~Iy`x/+ky0(>kjN3<|Ii7#CSgH~++MjNu`Yb&_eq&frAMG`%{@,~$6Slk#Ux4GezVa1lz,|*fiP~/gr&D#[_|56F^`4[a0ca/~zD/L3<r$ckCj2Uyy8*V~(7il?,j}M8Bj;{bTX8~9*[yi#zRP.rY`49c~_T|sDmOa'woJxK~~~"
private def l0 : List Nat := eval% b90List "~~~~~~+,KMS0?h:K`6/f~A4m$k<ji_vWF@~%#@YK=yA^{y)Xe~$vUD#b=vT$J69L~~~~~"
private def z1 : List Nat := eval% b90List "&U^Lm5Pe%:BnP*aB57f7~'u[o=OdJyBT[ygr%2zrx~&#oi0_FuNn6#br|TZMq6~$*=n_Sn]tQUZ9r1cJeHt~:Q(nO=[C'>io`YvT.e*~&X8HmVqD6ILY<G&ogyb~G@QRoj(>+izAmqM='r~%bUp2V{3x5Q(EFaT7(~0#hc^r_t*PqKY|gp=~C5d]ss<=Q`(=[s.5~F/?CDU.0wzEiV%#~$D37mU10+P}qrF~&:;vHw^;Q>*A~'ayK;4%7C(~&*MKCR(X"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "VIXWlo1)AzUow*KEiE[^}r_Ta$M~)yk+J_[.OdA`lmS/R=V'JOBc^2+~365i1zzxg)EiXZ@GcpdY.oI7<m~*>icsGrMN7F$d7zFeoYDt,2C'~$f4+'pvnY]4zxw$[F/m&JFI3~:L*vUX%IX683d3[gcZw`3g~%6Tp#b6C`X.M_#kwf?T64~1e.<2:5|.(q6OG/:LjY~bziDn5m^7p@N@i*iw~%9iTql*8S;,p[hzP~~~~~"
private def l1 : List Nat := eval% b90List "TgkU#&@FJl[yp/~L0kuh'=>k8cSZ_~Q{sOaaLRC#=P.S~Xk*pt|&?><{W]%~smYncA^2&f3KKQ~Nok5AK/lxj(1hx~QEI(uA/s<+8Q5V~7vir9.oCBPY>dh~2aHVqnke^4#GfF~&2|4YYRr(z:%VS~~~~~"
private def z2 : List Nat := eval% b90List "A=Ob}yR3Hs?p,R%%}jA~3eqg7R*r4gwH:QJ]tn_~%e9TyqA3ZrQEH$+J<`w~UWl/F:yiK}ItHm>wSo~,:DpfcFlmeocZ/U(MR~$9NEI%k$KTC=jXET;(~.D$/.LoZwsmRcs8'4~`awZfkDs39+XvO}$~%U$]<Ap^,3;>{N2p~(c/gK#_f;_5%FU]~(>o=mSm9kP`H*t~7g7(qchQ=oy(~UHNxv?=+w/~o[A./p;+~WKscT1"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "'?#>Ptkbv3i{<P_TRs?o=*Qc.X~QwMe]EdKuIf/y)1Tl|5zz4Z=/~$BiTi3EVLisLM@a`D2{v@uaU#~d:GMw6F<v[$XK)up[WEiek`~4<4oR=#3{FWiD[M+vf'OjI~%U/K[2{{c36`C[`[V$/dz~;{OsL]0r9.>}xnWi;gy~$kEy(F_/RM}t(V#_{(~+]WYL.c;(*C)2])}~>GaCf}66bhXYd|~~~~~"
private def l2 : List Nat := eval% b90List "%%ZZx+D39r^n(Ez~$yI4V#_b;|M=Wd1~$vwX:#<x9?nm)aU~%'+k_G4gpK]P[)F~$NzaifM?q)wX#Ml~$2G=_Yj}P?Mf$:Q~cLn2^/LPYttKQ]~;BHi%Z5za)&Ktc~):f0`rX)bq_I{Y~&3y1j|daG.=B]~~~~~"
private def z3 : List Nat := eval% b90List ">ASSHQ1L[*W'8A:356~,?4S&G`mssQmWT{Nfy~gMt:Xux:5OMtjC,G%~(X=iW%?&W=}^7F2Z[~o+fNNK*tq8bk7:dp~,dzTrxFsxv_v/@IH~vN3<T4.exY<p4o`~(O:3.YV}[24<2aQ~>+1GUss^bz_s=x~S4s1W?Z7e6ilo~M5`M?kmIJ+IF~$fM)_.(:T8C~'E$Sjs93H~)^.8SF%~'Yy66"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "A>xXr|`wGgrR@Ady]$o8M$vv~&ir(@0E&q*Uc&V{4ypk%LGl7~.6'|+'xm5u}P]GT96v)Bjcn~(YEE^Gxg6E0mlw4qF5V*:/~$Oy'id<JZ_&MZL]_hUyT5~9W^op2i;H^/GgBQqO%w~%COim{a}>EUbLoq2=+~41EXU#2'G'5rhvxW~o)Kj.ycWhjr7|%~~~~~~"
private def l3 : List Nat := eval% b90List "%*l?]{4F5swM*Cg~%#';5X%$%ye|Gm%~$smG(S?j&Nz<fw6~$nlF}HQkM6'h}0s~$'DkD_hq5(6FtXV~l.`:($@A8x#TvR~LJ_J'WR{n78gCV~)1zK|Z5tOQ0):L~)EFo@vv<:4KBo~::q7>sjm#{u~~~~~"
private def z4 : List Nat := eval% b90List ",H46'].7_HVS5uCiI~%?&$.57=q3?AwQ=e6~/GM/js&H`(9tZ>N)~W:9,(1MS'*wml9I~*KH;t3y6>c'T`0x~$]*D)IO_aZ:*dSr~SBppSBt#66=.Rh~)Yfc|S8.(yz;6:~+)HBrc4jT|<9G~'$6}3<*)Xz9,~&RU=&;OhOC_~19+v%'4r#~EH?aj2<~Vr9jt~GC&"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end WarmCore.Intake.Light.Stream.Stream64Q14
