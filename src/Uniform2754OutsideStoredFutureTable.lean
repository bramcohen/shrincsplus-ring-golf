import ShrinkFieldTags2752
import Uniform2754OutsideTripleDepleteWholeProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Future
open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

set_option maxHeartbeats 35000000

def short : List Token :=
  (List.range 7).flatMap fun i => (List.range (2^i+1)).map fun x => (i,x)
def mult (e : Token) : ℕ := if e.1=6 then 15 else 1
def row : ℕ → ℕ
  | 0 => (eval% ShrinkFieldTags2752.readB90 49 62 "+<'YhR=`8W3[?GU2P|~0oL4vs~R")
  | 1 => (eval% ShrinkFieldTags2752.readB90 49 62 "$5/?IxTbzz]be(ItyYZny1`]c_Pp_}6;:%8")
  | 2 => (eval% ShrinkFieldTags2752.readB90 49 62 "4%q[{5;3/|YbuIiU63B1$JS8)O0pw@YSu(0RD1:}2n")
  | 3 => (eval% ShrinkFieldTags2752.readB90 49 62 "%2AD*rap2AT=De(fCADX:gZqYQJ[bNt4K91aS+/$eP.2HIZ(H_")
  | 4 => (eval% ShrinkFieldTags2752.readB90 49 62 "@D}vxa(R7whNiMvJ'7bes(m/Ii~fMP9#)Dd0P2NJ3I.J=8x>:713:*o?J")
  | 5 => (eval% ShrinkFieldTags2752.readB90 49 62 "@D}vxa(R7whNiMvJ'29`a{`B%3SQs8o*$As[=VCSB9vY%UY{3pnA`bXB`")
  | 6 => (eval% ShrinkFieldTags2752.readB90 49 62 "&w8(w0F*it8V'M@F]'Hw{;uI%G[EyUMu{MQgE6ZNO.?^.@Kz9mOq1)nS@'[<}?qzs")
  | 7 => (eval% ShrinkFieldTags2752.readB90 49 62 "&w8(w0F*it8V'M@F[vy*da]dv+`t(uO_}UyBiTUH^4UcJ%prEje)awoZk|xYo5O'_")
  | 8 => (eval% ShrinkFieldTags2752.readB90 49 62 "Vlrh&?5j01PqESOtZnqwR|n7Q&xCGVcs&o:<3j~T3`LrU5MlrcJOyLV&XqGOjf7{EtAj(oeQ")
  | 9 => (eval% ShrinkFieldTags2752.readB90 49 62 "Vlrh&?5j01PqESOt>>dgA]:mYp0(YNv)wP5|;=hORyQ~mS0c@RX5.RasS1V%xUhsb:<L1`]$")
  | 10 => (eval% ShrinkFieldTags2752.readB90 49 62 "Vlrh&?5j01PqESOs#4zRAq^HDK.x^qsG%6vROmj>.9+f@a`oEcQ6vk)s'J5EH%/l*jasbL0%")
  | 11 => (eval% ShrinkFieldTags2752.readB90 49 62 "Vlrh&?5j01PqESOmsk?P_wTu&;|d{Qhg/jm8_1f$X:*)fb2tasqi?jQ*Z$&S.~h]Ld#lU'{<")
  | 12 => (eval% ShrinkFieldTags2752.readB90 49 62 "Vlrh&?5j01PqESOXE6B45mo4.PmnPc};EzhM1]l[t@@<vNyp}^U6B8m$c>3W{a#dUC/tq=R>")
  | 13 => (eval% ShrinkFieldTags2752.readB90 49 62 "Vlrh&?5j01PqESN`A&>P$mrwEf&VKPiWULSO4gmT(xS&NeSQh8ZPTh<1j[5R#s%2Vd7sH`OR")
  | 14 => (eval% ShrinkFieldTags2752.readB90 49 62 "Vlrh&?5j01PqESJ|T6_Zy48CHFS_/~5(AJ.>q?Aewi/GUl&OmA3&:rXx/wBL{y8wk=*K:an*")
  | 15 => (eval% ShrinkFieldTags2752.readB90 49 62 "Vlrh&?5j01PqES<8+faa?cCr$+O^xV;7_f66a.2AG;v}c+ZZkS^z'RXx{[5me0dcYjS8#^H(")
  | 16 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KiA`k$73@}~*Ic[g}e)eG}q;;)1$'4uGz6HL87DK}To|19(':oM'J'NaV|%ph^z5cY<A~GQ6Tw")
  | 17 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KiA`k$72y:AZCB3z^OG|J&A>f+4y$5wb<yI[r`Fwi|{TirohCa5^K=K`(B`S[_U#K):v1Mpp_Q")
  | 18 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KiA`k$71J=V8HyGK8=$`VnTIGB@+{deKrO$.$ut&&^'L&@9:}{?p~*$92T7GP$OQBh'3zwv)UA")
  | 19 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KiA`k$7)DH[JWk('SquS;mRQ#{BqpK79~h'O*<X|>~19pNt;rAU.r&VH`AL[^HVi;_S?;U`[C6")
  | 20 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KiA`k$6m+K@nAD*T4wg|nU6zKf8yfIROm1{&=S0FCd>`7M|:TAAT<lQG5;O.BmwMBBu&k67=))")
  | 21 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KiA`k$5e)o6m`3BngLlPb}>o1oF~H:?ZRjmGv]8XT/nbb=e(#2:@Zkty_E>?kD1+H.mJYRf'tQ")
  | 22 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KiA`k$1D<e^BK:zt)4<M0xv5umJn/PR?^L8mTN;Z5r6u%IQ^NIHy`mLp/3l&|j2*LH)9CUH<{T")
  | 23 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KiA`k#ywk)>uup#`F6K5]G;wQ7.sQ8/R'ooMuqlFhL7o}qr^5}t>OP/9r`t<Z+Sc5)GkbHi{~c")
  | 24 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KiA`k#39mQ[L?1^ZTRv4n4QwQ5<6`g=AVx/Skm~1*Xa>kbh$cyD3tbk?eDF#$h_4~AI#fT>MTT")
  | 25 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KiA`j|%[u+@UJ@X.AZSNYEW}N$Y5zS*Cvg/+B|Szqo:4;_/NanNyC`+QxekHIpMso&hvTFv7xl")
  | 26 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KiA`joS;FZOi4a3);O_a3o?XlvQJ%9~d'd<%c[*3FqCe5)WN}Fjaw8tl|6cGY'`Ru}RVR2%Vdt")
  | 27 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KiA`j<W.Yi%1`Ov=padE@lJfSj{0(i~6tHfvjY^D%GF}_l[PEe<8wkWaR&uVr$3Ak:c@+eAU==")
  | 28 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KiA`h$a(COl$bh%tjGx17xA*g(y.$<$7nbm`~f?5Bfy=GYk3`>]I[.v5{qd_}u2.$:C}Hp:pb1")
  | 29 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KiA`_&0;0'8Sn96Fvh<2NstW<uGR$#l1k[EUXe`HmcZ66qMEPmKijpOYEUapTRa*{L*>1uu(cx")
  | 30 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KiA`:s{TsAF3U}/1AZJtub?.sDy9<F??j'[w{f[:SNZI<zKAunenP6BsEi9f|'DMz{=J5>czrm")
  | 31 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KiA^[VDdiW?[%l2_dpq%&]Ee&:_%]u2io{iS'%[+bo:XOO`b_Hz`V;g^qgi'{zk&ACURHT1x]o")
  | 32 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KiAW0DS2gEwZ@#FD'ua#C#fj}vF:_0GRpP#2TY`e8W}rKb}M{?wMH(JwM9u28*FRQY6X<*9NA'")
  | 33 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KiA=6%crW|:>?YUR}MpYN~NENv6=jJc5zNI%`nNYYU1uwE8W|}P.zhN=_u/XANZ.zN@B?1&o&~")
  | 34 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/Ki@.Rx2.=#Z^a$#pBEVSRoH1^Z;yeDEtv:6Jfq/Sieyr_m>wk4:kO{4@sbI3@D^vXr&E9+M/JY")
  | 35 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/Ki;LuL~/[@oj4G(PAXSyHW_/yGhHp3[zjoUK$fS6;[`(eWxVUB+DdSpmqn/~|}NGZTFafWbwey")
  | 36 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/Ki&o2>:M~T+qvU@]_`U&}$e8?@GHP@JWgY%L70y8[mY68^cxPe[ae16LUt|*H[z+S*B#Tylpm$")
  | 37 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/Kh7CNf';ue4/p[X)?7.<}DX3qy*%+^V.7~9MC^Co;(}_zNG@<{OJHEwVs[]nYq%xb$&Uc&Y>&l")
  | 38 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KdstHt6@m{(h;#H5.iKKEPW^U8NDe'Y:/llLn.3r:h8v6_*]NZQLsV4p4CyjKpm]|Z_?mf+T.V")
  | 39 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/KVOFUqBlS]g9Up0n&eG0s<$jR/fSU?^).Kl}erD`xVPpZ>Ldi8B)9P<`nVTj:6KkRGT2^m{}eM")
  | 40 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/J{$;:SE7)79v^600a%n@7o*j^qWp6[Fqo+}#)1yx)ZEFM3k<`;;tX0aeeS&Q+q9G~^K}75T_+r")
  | 41 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/HVEqkSkn$EJ4Pwg>YSG2ScF1;nOO?{'AGsG/>7&BhX4pAl/M%XOAZqY+u29f(G3meN8K`1cD`3")
  | 42 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$/>}HyBl5a'XDPS7^DEYqOah0dn'hX1p%5`YyYWo5;iql7;+;A*o@W3f[&bm)rR:EL1$}3YS~xqu")
  | 43 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$.rfwbi2UUa>b$tH'Mj*&#xszo)u1*Disx1/MP;]B_&)0~E_]MZ4x47ZY&xKJUY0:4d;#_jI}<+i")
  | 44 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$+2$Rs$/GWC&qlwzf^x7DD<Qk26;}J_+u^^v4:@s/D1V^@FJG4[;vvLtn='x?+UN'o;5#M~)6j4k")
  | 45 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+$$?2p>B[50Dd9Q:}Q#?x/att@FO6`g'$F[EQVsxiXp=L87WY5V^48~d#g)<7^aJ1$l$S%h.oL7R[")
  | 46 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k+#eT>5vS%qFe|X/NCgPn'{I9J=n%L)`YxCX{0p^N{J^.oZh6eMAyU#jEXe[~w#v=2%dTFPp}mvVmF")
  | 47 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k*~OLwhQQIqY_rd1~}wPTyS28FHU}*s%lJM0aW`6s0A8bmCwBgz>l$`=:Q~ITkK6U}B]xzboJ4yUE5")
  | 48 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k*yY9d?F|FuiV`Sz}ySi~f&_KaCf3ydYZ<~II1ZSB:#_ZyN'xT/V:s9LpHhN}ORls|LSP1unfeI@Hv")
  | 49 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k*f.sp1.]Jj~MAMacbztAMCVzax.>_8[G)OGDPOF{2gvB@#c@c0T_R9Jj7:Hb/2W_)uO6wg?(JCt+&")
  | 50 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k)rQ(J61;x)VgN72sX>l07[eU0&$LAW#90|YO>0AP]}s)]rP%A=dC8VQ.u)#o=p@eq4cDm[eVzr=y&")
  | 51 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/k&HtqOaHN'Ugs=|8Zi(|QpssQywvy`CbV:ckLY0.5%c$az/[a/Lpu9WaIXjl:.`2mcQ'N/~ceEKMp}")
  | 52 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/jtoP~/&oUr{cJ:znKy1JiVLuwTJ^%e3a&q9zPi#4M/Z1'DGgAQ:mm))S$ep/[o+IHs^.mG`=^0O6;u")
  | 53 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/j>+)jNQS&f(^b+JNgna?$6JKp)BQOVa_S<v.hl9ydqe([Q/@W{SuXrtTzCs)I^#k)wziD6c;myp.C~")
  | 54 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/g{4YzYM&fYH_c52>tATB.G6`Sq5kQ#:@'G).>EJ$?ISgKhy.M?t2pY(.88A?O%PyU1<*[bx/XqSc=^")
  | 55 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/^fMnVbgcFo%pVNif~_Sc]?5XnUaq6T1F8h@/m/.JsC+J|Z2@<oMc*?l57$1M.>e?5<0tJ#Yn<tow.|")
  | 56 => (eval% ShrinkFieldTags2752.readB90 49 62 "*/:N<k[Ai^_/~i:#QUr@(|6;t+e|'&lhz'1*Ln@(0`DBaxIpbDhEp/maks@*@>3$3;''SPoX3|fxk;f&")
  | 57 => (eval% ShrinkFieldTags2752.readB90 49 62 "*+eL(B||;&98dc.l]RN0%XadNz]_Ewpl}K}K5l:>|B1%/$fTB(CG6>Dt0ZzU[7~nr.o9eLqX*RctHk^P")
  | 58 => (eval% ShrinkFieldTags2752.readB90 49 62 "*&)x.<snE:R#i8zWf~L.keQ#V_^KemGmS?ihrroJt;vD%|y:kpJ<5@k3no=e*[|{v`(giV'?2.q``N&>")
  | 59 => (eval% ShrinkFieldTags2752.readB90 49 62 ")o4&W$vkx~M5+d&Csp9kU^U|j'LH;?oQ}k5)2eo($[~:1np*=Jm?Of]?0pT)Hxnjb6.O)]yoo&u3*`)[")
  | 60 => (eval% ShrinkFieldTags2752.readB90 49 62 "(xCu7gAsjTIpKC:>2`fv2ojFq=k|d[D@p';10F8kC%x>6}(TgBlj}k'y7(AK3=ZW5]$>bI6Uu`p}?UjM")
  | 61 => (eval% ShrinkFieldTags2752.readB90 49 62 "%C(>mX~9/2B@.s^IjQ^;M;6p>12?sc3+[Ht#a<m2B>t*%6r4tX`I/Dgbho8YUd[}&1w36+Gdtg%0m*;9")
  | _ => 0

def fee (b p : ℕ) : ℕ :=
  if b < 62 then (row b >>> (49*p)) % 562949953421312 else scale

def wholeDue (b p : ℕ) (e : Token) : ℕ :=
  if p=0 ∨ ¬WholeHits (p-1) e then mult e * fee (wholeJump e) (b+1) else 0

def wholeRelevant (b : ℕ) := short.filter fun e => decide (WholeHits b e)

def wholeStep (b p : ℕ) : Prop :=
  fee b p = scale ∨
    28 * ((wholeRelevant b).map (wholeDue b p)).sum ≤ 2047 * fee b p
instance (b p : ℕ) : Decidable (wholeStep b p) := by unfold wholeStep; infer_instance

theorem wholeTable : ∀ b : Fin 62, ∀ p : Fin 62, wholeStep b.val p.val := by decide +kernel
theorem wholeInitial : 3700 * fee 0 0 ≤ scale := by decide +kernel
#print axioms wholeTable
#print axioms wholeInitial
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Future
