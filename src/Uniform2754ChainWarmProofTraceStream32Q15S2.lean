import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q15
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
def s : Setup := ⟨32,15,1,2690730259613383279218683,Cube32B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~~llU+p:W>}[iv~kr/Mt^xzff/O~A@/=n(73m'R~Bk;I%Kg@Y"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List ",PA+x[T9]=ojN?/|+5YY,`[wL]g.a~&3xLxp^,>|tl8;w5FBYvUp/=ej>yz~.v+o%&_Xg7daPn02O,4.Xwu3|A_t~1{G@M1F0k:hlXeN%@>u?:59'#kS~,kNO;C7L$/5(%4|p{lV&&yaVi<~'PJwWJ4?Er}E>Xxvfrp=SB>+Y~$N<PcP*CjKx<Wi/22bt2Xn1X~D'O$Oq9m(3no+a6Hj.;3lv~(yj?d2t[99=+tw0w,^E6f~pH31BKWB1D3*^=P5QD*~+5DTtcl1MvE0|X+N_x~`Z&txs;Wryb(n#LT~&U465X>`f?lvu=a~05K+eOCEh]+}o~~"
private def l0 : List Nat := eval% b90List "~~~~~~~~&=>K4l4F(6MjJ~'B&L|#$hPGPxm~~~~~~"
private def z1 : List Nat := eval% b90List "(;r5Yhd(+mJ'VRT'_nDh~+??u(f(PIg_B6C}t$v?Z~(p4/Ga/&H]e;_B4>#bJS~%I7P&Iso06NxYUJusY/[~_)C8Iag]u*u&4Wb1Tan~.c;@[$xYRxgri2SIx`P~$DS@VUQ<';Lb@1O,ZkL~.Xy`=PK//G.6L2y,aI~Y9_WvWFkY{[TKq>9u~$dEH<I+Lq*Hf1n7;c~$}m@wC02s%TYCrh<~+3Q`_iBSA'VDXC~<#A]OtLaa[Q}~Sv91e$(n4h~_<^b&5,,~D[ruW%"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "%?nN.^ZsRF=#+ZK*%>[=2tka[O=i~BltNfB@+.D/{4VlzIn>M]|Mxpgh~mCXqch.o?|4Qpfz*%)W*([Y^G/~I/SiJ*U]qB.O`WP^Bj*x.5gW?~,K>7}UguG};wud]l+36Wis4{~$Ns_FOo:T|`'R8f|;QI7I]j~2,(:x&k@XHkl1dH&v6ef(~$*@VL>pC)&HCsbNxT=Tv~(LKn[_]m.FE*fa@5:C~7xpM@&57cZ$5g)bC~~~~~~"
private def l1 : List Nat := eval% b90List "$5:Rh=*w|UuYlp~]5dk]la`M={wm~}KW8FCa9*C;X,~$d@v#*v*|yffs{~$bA`xR;lGW>H*+~$h;S{d&{75#`}5~%:@,ms7G6vBPGx~$2Qjnsay?qhAY2~o3j26XI%BF9$c~7$w_;rJO#@<#D~~~~~~"
private def z2 : List Nat := eval% b90List "$#/7OH}Wuc7[y}`BKaF&~ftY62F9*gu+4tfP]9E9~:<RXXb5P9}$0%kQn<,m~)0JVP1:r&932269?J`n~$5bSuE:?46s/|qGm^T_~2FUdrYcjw26X9#6/gn~$C5O@FZn4bi'I|_XI9~*jzuB],XNCiw6^ak'~A[uL,OVl4],B.O&C~fzrx%Kg`bP/`yIV~c2t<IH/>A@pJ_/~&8Y4hQ71U&.</~.e#q'|@qp2s~<1=U'H2.l~E/8o}pN~8u/1&"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "7O3L|m&JA9&cf8Aa7Oc(;^Y}K#~%Kv2c_Zp{UrSHf}m8]DHkp8MiI~)Y4UcXZfP`T@2eV$owFv=IvMN~&m)'xC,AIj,,nbUO4]z1U{k;~$*]fg&GqqnXsS.*(yVEcl[2~4{1^D'px'1D&OHmZ5bi|m~%%J7tcAAGLI7A$tIaW$^~3LjVpHnTfJ/xd+tHH`~{s)NC1]*Tp0v2ZgI~&yF<=BnoT@Eflga~~~~~~"
private def l2 : List Nat := eval% b90List "+FxoYtL.yT$093~*^#rF{dar=0C^.~)Y?|3JmXmjSivO~+dJXzidRw>UjG^~(X5aU'}@;fd?M)~'W3tFds;F.#}E?~%q.Mcc3]GI{d(2~$_9C@mAJ}a3%]N~lWdMlsf$.EG6&~.e0m<(VFh5s,_~~~~~~"
private def z3 : List Nat := eval% b90List "%5d(_X6%'D5d1RTslXK~xsp}}msjTwDxPj*S[4~*itoVE7vre5*tChMRt~g;`zp6xKpB%RKb{+3~.+TR}FY#E/#dCK=qZ~$@nhE_PmkWUOGLeMx~/$kfs<2PF||vs>,X~dMGM;jn90?[I0ii~%dsp%PpP[C>tCwB~)0Po}n48O_+Oxd~(`Zqz*ctRO>Uq~>HM9iCKo]*r~}4l<8b*Os~%9{9LU5Q~&,&ZP<~${9X"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end WarmCore.Intake.Light.Stream.Stream32Q15
