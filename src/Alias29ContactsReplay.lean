import Mathlib.Tactic.Eval
import Std
set_option linter.unusedVariables false
namespace Short2755.Primary.RootGame.Alias29.FastPairs

private def B (s : String) : Nat :=
  s.toList.foldl (fun a c => a * 89 + (let n := c.toNat; if n < 44 then n - 35 else if n < 92 then n - 37 else n - 38)) 0
set_option maxRecDepth 50000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 10000000

/-- Inclusive rank counts, indexed by upper bounds on the three digits. -/
def rect (a b c : Nat) : Nat :=
  ((eval% B "/$K@zC[3957'@C70)+MxVaQ}j{Pqtck~ka)=@7kD_@}vP39@:}RWT:4L7dS9F=#1pB&a88Ca*_#2*K/2}~0qv7<_~BL;>&Y'+%j2a$*fV&il&fm.2xDXkHc#B>R4sGRKG9EmG[Ez/b945)8x$V1kL`Mb+P+Si3rH&{vHTBi2roD933MI_R'zu&~{V(tVD.I0Fnmpzz':d854k:U(0c:z`m#.XrW<NGLvi7bxV`y>3}a'nzVk#p|6O8VocNI|LJ#%Xx2}p:uI7/B~]iu&g9_G2l6_DV'1%Ca?>M%aNWwa0j3p6?xI@C(yR@(/7]:O`Mf(^.P}nqKYg;miIeX`jN[IteV)s@06c*|'J8baXNixoXS^0j~Qg%[v^L7goZ8A9q:s)0%R$E`+J$+P}:yw'1<eQNCauH&2pd)O6|*]]_YK11*%%;'1*Rj:_hpXWhS%UddXY27l1v~1Cvr>5:/55y<6C7GU[>gC;?:V]?e?S&FGwB}hfv:Y_7mWWewK@:sXQ(NM5w`^1coh]L^8A3=NX[kx$Hc4`7^.:W}z4*/<:o6>YG_|$K)63]35=0kvn:_i`f~4^@E.6&^LpR_lL0}Jl/1vMGoiB##jJ>4+aEm6b]:A)I?PmZCd%JeaisaR|kj5kQ3F(Cs*&cS]C[_@=F*a?}Km7$=@%1sgL^<Qq9|9H+'W|z3R3A)s]Ed3S&QFzU?TN|]a0c?qy~+=e.?n'|wztGc+sm9zFOCaM:~ABR9*d}zijCpL<%fKi(pz3Ooia3D_R#G|z35n:5~f}[6Ww&JSWoW^m88w*$BvEmjF#)%x;ab7'CcT4;Dl:~xaz7:Z~L/)GS&@k+)^0UP4~><P3VuERtUl`5NKiSJOeLN1d=LA]L%$eUV:KLD+3zkohwIV`;j)h+}u&L<tm1rZBkSu.SCe=V~y`$39mKH*P_ee*cL*J&:^e$U{:%/DCtJ^S9l_Qnl/H7.w83E7%[$~nh>/H*byi|OE5s>rU9WK6#mI$$EwA.Q3A}|JpVs?oQ$J$]P1Tlqe@S%5:~qhL*CGq#tNr3%qv|z)?40`3QhRC9dhMX+^{*X3aCqiqQ[s%8pKY3geY8IP:?^=@Tq4HQ2q4c5*1':*0(4}>B;D.h_Z8^SrDodT]g*:FD&ltIMiL/]=:k@v2)%%fw(~hk[{N['wX~M5Z>F3frB>}OYtsMdD@'iwZ`z*xQ'XIS&gKl$W/9r|W{.GsOl([=&sC3Au=l5&yA1`S'onMuBK<]lb+:eHiUP{6ntJKW}UY@b$i4~mm85~UMKM[:P$36UoRWc(Ps.}|qXGAZQv'FLBT$H0d/KHlZ}hLns5RZNjNO&rVp2J&q3?rg)HjVnJOpT[I@6@.4`V@F:a.0em.+xEn(Qp&schZk)m<qFB;7pT_cUf&k2B*QLd*@N<?f:1MzIh]`r7@*>hly3d?9F[8zL(V{97Ll4^MzE=LXPR]+A?%O~iFc<'p`UfVH_g*{An|Pz(uc<JpRt/z^K3BS:4coy`B6@Oqc+:[xb4y*|Me~:/rJc>l$Bg}FmP|tO}+va6s>r~ZK)q.LOx$.J5#bv[/S57b3lvH8)=U4k_fVfyeC{gPcfa/AU`eIDjzjWnNBI4JIf1(jrQ~bn?ft~NhC9@ULl_]bHeCPbEA=Xd;E%HSc69)Rk.eJ&qd'*Yd':0%rj]XEh1aqZ/UI}&e]6k$e}rf(Q3}L`WQ3.D;nmDdRb3Di}Jb<L'%kWguJq~'P$1zk3ZY[:Z&%Kn9.uGEHiUKJj]S8q3hS]|40J&i2h1&t~GkCTl+16dbH[`ty5LXm'Dq7[5`QxB6*~ttN}#'>#^2/oQ6l.'UNYE83Nqc#GCPh/^4T99cg9~71@x{b<_Xf)j^?q]{l0G;ZXcqS9e6=W%u%i^WMYs&bhamXO<{qrnCA]]4f?b]oA=$tdD::c#3(?6eL$gx^cLsU9u@3s{X7P_B6pUN|NYFN81pe6MFZ>z&tj3P}%*)(E|AG~3kk'Cd=WdpLO3b7:vt6?6^?<bS@vqjK2wqN2w2'c_yz#~aiN{ednOx^*#j(({4+>9Xty$HPm3Kk+4Xp:EZM[#FLYqXeg'W8EV_}a{VDAl@Vl_5Ef7W8^b7x3n?G*m9hge(qH8COE'V>(NZxK>DSZ0Em.X.p#8hq+S(b:h./;Uu6@0uP/='JiwQO@TeVG[VsvL<63k9*4'>_1dGG~1NuE^/+0E$wFp[+1H(trHi=`.VRH)}~1sv?n:sv~3rrjf*a.;0+hJ*sAcD*3e~Ue[vo~%@X)@L?]Murneqo;3&0/*aeXFeJsaoaY#mQf5IoO6lmN|DJU$zdJJ=E%EshV64cThsh1;|/slJZQ;Mz(SWp$5YeG_<av.e=1URs4|[WfC%;{.4v5M9RvdAWQeaJ6LdEv(9~]wXW13<ui;/#U/8gnl#CY?_SOrP;rEw~q8G@yd7cs[bM9y:}eI$$JL?@9kbw=`Y68{@p(*t1x:4w.PK.u=&pVrFrI_dDwZk7S76a5%EM2X8M_Cm0BN@2[b+hu2fkt*]6$sR_@aOLJSg@@B:?2j%07M3O')L8;+^`dD9`yLMO|Y@o[`4t.D&lPrP]NI_NCU}`ZEBBj^ExR:4~i0UQ$mr21~Lj>&A3uX?_5ik4'@fBm?V|[pU+SyH`aMN`5IIlY'JUBnq<j&hr$`{vfPuN?|dW~tvNY;7FR&KYqGXhnE^;8|$Lxo}ITK{+fn]:bl%oQ:fVQFMAwP2cSq=um]#~1@hEx''FJ<]^8zYyP0|S{_$~vRS]vpUJ)o':c+QyuBr:;u|RAZZ)a6zgfWf2}Cj:Q2wpm'm^E3@LBJAczX8qWbwY]R_*74QiUi7obXuoR]n=_th:ObXUZ|b&>FAP7ZQ*87Xtlq6G='Y`mnKZPSt&'fuLP+dQd>C]2NR[IC$Pm}(Lk[9{E`&z%4yk>Sk90{v1^>l5.Z>4Rv3}A(t8R*6B@Fva>cW~(oAvq'CFVN%8DdfSl7.J3*@p@aqosN=X6E=`F<tT?%a<yY`idk]6G5Ny1}=jVhQpxU&&'#t5GANpoC?BjxrV9Ea@^ca0fH4:5q4J$X}VK~E#5t34[yZeh5PhdSI_l|0h<gE=rC93(X5X)6v#GS3A/L^>RiW*C);Q4TX=}{KP*iHK})_EFU@Gz+M.MeL/7]NASZ9gkG)%AVvN0QIH9]~QFdi:B8e~I_Dn5oP.D85w449zxX^jIM}D^Gt5fyF2l8~V/|dV<bXfjt9i)Dq+W=@`ua_AXOfIM[j8k<*ZL9bVE}y{5LTyqI_>dWl&{_HiR1OLB<k`<B=q(hU%Y7|N{fVj).JV$d*_B=Hr&b4PDA;@E8IL^>QFcCTNggJFp~*pxT7(~Y:_Rwx>P>CY44<xyZJ{Bm`SfY$u`=f.$h&M%#enEtED=<_DP<+rL*j^v#qd?7SqTkG67>)kNY1?j.jvju5hB'Y&n=Q'wL&&ctke(o|Z[aiBl/fjwXHorXC^@|gJ2%0U3xm(}VTwaWe*[Ppyw1KwHC7lJ.DH1*+v8jL25XU`K`J$N8g>RQjJG`6z9R9~2X]2E*i;u)I(/sM?n2]kNIuP|j+Y]BVXy8uVtTs.TaKiW<h$(Smgi[q2|iQ`x@|Q@FrCSm2ACu@pK:6dM>KLs'd&fWHw}Tc]pRC9z'i/:W#DZ]:pF{~gVwa~|qDezO>/wZE'z(R_D|+2]H>qP2Ia*]Bzuz_TPJ+';FzYPTU0D2eg?.ZZkDE7jd@(0S?W_*S6p+k$)Bt`]CEl{2`tJ(4.=`WGWtGjQB+EA):g}=/6w>d`KHRy9fjZ6)F>}|M%UkwbJT}w+CL{.sPh9+AcbA'mx3Qt#q<yk%Zb(XQ=GR_l~`ph7@GNx*Z/i38xfQA$T|Oc@UO~]>HfcmO?ccAlqVX#8>ve.o?;^qC9quz3l%nY2*E{1;eZ7hdKN.L@01zA2$ov'X[CNf6YDnkVmkg)n[hF$kIJ#o]@p^62U7c{4z't~<B6rQ3Xwu|)lFiQqF8+w_Gt=VcUR0ZG;dN$]XQ6~V:XXe?EdfLY7n2X^[h={$sdIwdcYi{'?aGbI/m(eb?Fy7xA[IcHz7JZHzuBNGW'epm;~bf&tr$h/N}A)m3~YHT0ZoKwA+35((4ETjt85=3jOZC*%7LMVA`=#ZY|xG9dO*A3jYy<`Zp<C5`.1Sv%9m@:=HtQ5B$HfMv6_|]}n(hla_9q_~4Te[U%}f@#aaDfUfDK.8qqn+4HYd*tX+6Q1>]H/8|Vea1b:*%bSuXu+4;V&J01HIDpQ`lHx.s6Vz4/4$mSM{>BH)0kCs1cvU7c::G}Er)t'R6(}y[=;1N$p%vMRkBJ#ZmI7y|~lL:R2m1}z<z_p3XoX=@5;bsGD6IxN@iRW@[7+t3K8/v^Pfe~d3Y(e[`v^exxK{|%ll2R7YgEFX0M%m{ZOVq$.</D&QvV&9s+prUl/Uj<L+}ve5`+_aJ.0]y?FrK+H)*FY{.}d68*k0{_#6bsB40x;fIJsb0?[@8.wHl2t;QOW*a+b7112%=vcTsE1AUuWssFFNw8=(F3|)?=S0`+vf9}sOv;7HIWLD8}EHOG:kG3mD/syT)y7D+qKWX&V}B5'>5ZefPh^G%#5/|j4&*tK#CGT8_%oc0uwX8%PS?~S8FY>w)K;i^i]R`sT$Y3$>Rrw)0VrUl+dwX36+y0Xa[HpJRe~pCYRM_~z/zRR.WGb1N`>[V%Uo[kr/w91X=qckBPLV+GhoGkf[Qf=Y+d<d0t%4(H1p7b+8mT|MDZ0a.AcQ3{6Ub`V{n:5h|0uKh6f%x#RF[6):?+dm%Mq&jUbdrA[f_A.yjqh*4H<jy1@+BM*?=BtCyxfBM$") >>> (8 * (322*a + 23*b + c))) % 256

def multiplicity (i : Nat) : Nat :=
  ((eval% B "R$`4rdu=IUIyCm>P>gT$i};S3RA6JD/m=qbKiN`ybSe3t;gc|3h.RT_u{NkR27R'9l}U:pRo#+i2Zq&z5)'@l~qktyv7[4I7Kk|nI[.:VN7+i:db3+dP&QA8f:R~**nH1D/mQ^A~h(7m::K2#K(e;GZxHK{bS0DV$few'$oc$/w*t4_oazfU@jYy&|pC$2<56r(.zFtTM`T") >>> (8*i)) % 256
def code (i : Nat) : Nat := if i < 153 then i else i+1
def aa (i : Nat) := code i / 14
def bb (i : Nat) := code i % 14
def cc (i : Nat) := 22-aa i-bb i
def rebate (t : Nat) := t * (1020-t)

/-- (('aA', '*', 'c?C?'), ('aA', 'bB', 'cC')) -/
def g0 (a b c d e f : Nat) :=
  let ad := max a d
  let be := max b e
  let cf := max c f
  (if b = 13 ∨ e = 13 then rect ad 13 0 else 0) + rect ad be cf

/-- (('aA', '*', 'c?C'), ('aA', '*', 'cC?')) -/
def g1 (a b c d e f : Nat) :=
  let ad := max a d
  rect ad 13 f + rect ad 13 c

/-- (('*', '*', 'C?'), ('*', '*', 'c?'), ('*', 'B', 'C'), ('*', 'b', 'c')) -/
def g2 (a b c d e f : Nat) :=
  (if e = 13 then rect 11 13 0 else 0) + (if b = 13 then rect 11 13 0 else 0) + rect 11 e f + rect 11 b c

/-- (('a', '*', 'c?'), ('a', 'b', 'c')) -/
def g3 (a b c d e f : Nat) :=
  (if b = 13 then rect a 13 0 else 0) + rect a b c

/-- (('a', '*', 'c?'), ('a', 'b', 'cC?')) -/
def g4 (a b c d e f : Nat) :=
  (if b = 13 then rect a 13 0 else 0) + rect a b c

/-- (('a', '*', 'c?'), ('a', 'b', 'cC')) -/
def g5 (a b c d e f : Nat) :=
  let cf := max c f
  (if b = 13 then rect a 13 0 else 0) + rect a b cf

/-- (('a', '*', 'c?C?'), ('a', 'bB', 'c')) -/
def g6 (a b c d e f : Nat) :=
  let be := max b e
  (if b = 13 ∨ e = 13 then rect a 13 0 else 0) + rect a be c

/-- (('a', '*', 'c'), ('a', '*', 'c?C')) -/
def g7 (a b c d e f : Nat) :=
  rect a 13 c + rect a 13 f

/-- (('a', '*', 'c?C?'), ('a', 'bB', 'cC')) -/
def g8 (a b c d e f : Nat) :=
  let be := max b e
  let cf := max c f
  (if b = 13 ∨ e = 13 then rect a 13 0 else 0) + rect a be cf

/-- (('a', '*', 'c?C'), ('a', '*', 'cC?')) -/
def g9 (a b c d e f : Nat) :=
  rect a 13 f + rect a 13 c

/-- (('aA', '*', 'c?'), ('aA', 'b', 'c')) -/
def g10 (a b c d e f : Nat) :=
  let ad := max a d
  (if b = 13 then rect ad 13 0 else 0) + rect ad b c

/-- Low 64 bits carry the centered pair and high bits carry the displaced pair. -/
def combine (a b c d e f : Nat) :=
  (4 * rebate (g0 a b c d e f) + 4 * rebate (g1 a b c d e f) + 8 * rebate (g2 a b c d e f)) +
  18446744073709551616 * (40 * rebate (g3 a b c d e f) + 8 * rebate (g4 a b c d e f) + 8 * rebate (g5 a b c d e f) + 8 * rebate (g6 a b c d e f) + 8 * rebate (g7 a b c d e f) + 4 * rebate (g8 a b c d e f) + 4 * rebate (g9 a b c d e f) + 8 * rebate (g10 a b c d e f) + 8 * rebate (g2 a b c d e f))
def term (i j : Nat) :=
  let w := multiplicity i * multiplicity j
  if w = 0 then 0 else w * combine (aa i) (bb i) (cc i) (aa j) (bb j) (cc j)
def row (i : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => term i j + row i j
def block (lo : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => row (lo+n) 165 + block lo n
theorem batch0 : block 0 16 = (eval% B "{W?5EHs11=S{+jA") := by decide +kernel
theorem batch16 : block 16 16 = (eval% B "$7uaI&0@_jLb_5:M") := by decide +kernel
theorem batch32 : block 32 16 = (eval% B "$Ky%LqyQIVlq6@)q") := by decide +kernel
theorem batch48 : block 48 16 = (eval% B "$COr[K}:%^=H`{A0") := by decide +kernel
theorem batch64 : block 64 16 = (eval% B "$U2|n574<{:bXo8y") := by decide +kernel
theorem batch80 : block 80 16 = (eval% B "$QTP$gT|NUei~;~o") := by decide +kernel
theorem batch96 : block 96 16 = (eval% B "$L>KcZq'Ex(|xT+`") := by decide +kernel
theorem batch112 : block 112 16 = (eval% B "$972dI|w.bsW^w?U") := by decide +kernel
theorem batch128 : block 128 16 = (eval% B "$3?eOuq^}z47U(M]") := by decide +kernel
theorem batch144 : block 144 16 = (eval% B "$(Ubm+2<DJ^U9BK1") := by decide +kernel
theorem batch160 : block 160 5 = (eval% B "rRD@wy`hbcYaS3:") := by decide +kernel

theorem splitBlock (lo i n : Nat) :
    block lo (i+n) = block (lo+i) n + block lo i := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    change row (lo+(i+n)) 165 + block lo (i+n) = row (lo+i+n) 165 + block (lo+i) n + block lo i
    rw [ih,Nat.add_assoc lo i n,Nat.add_assoc]

theorem pairCounts : block 0 165 = 71034368512 + 18446744073709551616 * 129751688324 := by
  rw [splitBlock 0 160 5,Nat.zero_add,batch160]
  rw [splitBlock 0 144 16,Nat.zero_add,batch144]
  rw [splitBlock 0 128 16,Nat.zero_add,batch128]
  rw [splitBlock 0 112 16,Nat.zero_add,batch112]
  rw [splitBlock 0 96 16,Nat.zero_add,batch96]
  rw [splitBlock 0 80 16,Nat.zero_add,batch80]
  rw [splitBlock 0 64 16,Nat.zero_add,batch64]
  rw [splitBlock 0 48 16,Nat.zero_add,batch48]
  rw [splitBlock 0 32 16,Nat.zero_add,batch32]
  rw [splitBlock 0 16 16,Nat.zero_add,batch16]
  rw [batch0]
#print axioms pairCounts
end Short2755.Primary.RootGame.Alias29.FastPairs
