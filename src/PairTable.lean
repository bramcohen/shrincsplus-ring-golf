import Mathlib.Tactic.Eval
import Partition
namespace Short2755.Primary.PairJoint
open Windows Credit ShrincsGolfCandidate.CodeW
set_option exponentiation.threshold 100000
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000

private def d89 (s : String) : ℕ :=
  s.foldl (fun a c => let v := c.toNat; a * 89 + (if v < 44 then v - 35 else if v < 92 then v - 37 else v - 38)) 0
private def decL (s : String) : List ℕ := (s.splitOn ",").map d89

def choose (q i : ℕ) := q.factorial / (i.factorial * (q-i).factorial)
theorem choose_ok {q i : ℕ} (h : i ≤ q) : choose q i = q.choose i :=
  (Nat.choose_eq_factorial_div_factorial h).symm

def word (l : List ℕ) : ℚ := 255^2 / (↑((l.map (fun v => v*v)).sum : ℕ) : ℚ)
def costHole (u : ℕ) : ℚ :=
  16*u*word wt0 + 256*u*word wt1 +
  ((List.range 11).map fun i =>
    let n : ℕ := u*256*8^i
    (8*(n : ℚ)) / (↑(n / 2049 : ℕ) : ℚ) * word wtM).sum

-- Costs through both exits and through round 12, respectively, scaled by 2^184.
structure Table where
  u : ℕ
  fill : ℕ
  full : List ℕ
  front : List ℕ
  ref : List ℕ

def data16 : Table := ⟨16, 9522096,
  eval% decL ",+zBHk]M1,LX9bsQIt=,%~M$];1C^N,0'`^g=JZsq,Ax^S6mv.IW,dO'[sQ4C7c,$Al~~a::3F#,%;WmYO$[jJL,&U4UH^>A:7A,(8$byCg{61T,*=+>Duvt?@>,.bm~uwT?M0=,1H0cJ$rJVxE,4A{(9w_xy&S,7FaB#q)Jf*/,:Ll{&JrY(u.,=JeNi[fZ(iy,@7;@;n~|27*,Bd<.=SYmkO|,Dp$M9{K?1|R,FUQE$=MTiV=,$gS)@t6LWzS|S,%[Ac#ktOSPJE$,&tZRxBj.C]rus,(f%]ifE<ha~Lo,+Cm@DBCsT0CG0,1)SK+HoYU/9WQ",
  eval% decL ",/z?nx.G#*iC,73AeK(%LE&Xw,{BY4E@p*Ee(X,%VKv.alJ[UY$),(;SIezcEj&b'N,.4Rv6ba;91VWA,3?3e3:3g%o:}r,9Ldlz)zws:9:^,@D=@a%/cBBzFX,G`K<0a`e$3M%v,N}$=*(>q$T<{X,Uyft?Qw3Y/E>N,]8(<ka/Hgxa)z,bTA2Uc|Mj~dl%,fdjBC|ir(&(yU,i]y0%#]^Dr&[d,k=7`PR}XX7xL},ka~km3b&K{kfi,jxU^WmC)wLxY1,i3`u4SZ;Z{rBg,fUJ|?%yZ.J4}y,)xgpU3]Jkj0ngs/,.fm#tU8[eut.>{d,2TeVf2yOb1r'>z&,7bRxgRAoS5i;cit,>X_V7<tDPg<;#P(,Gk39t0Cdg`HE[_?",
  eval% decL ",,$Hr*?Qz%lrH]?Ljl>m^mgm)($,?W.J/Z9F@L3{Q{^DU{_i?.VeO,%MF9#~7^558&g#F^6;FS2(DQlL,CdA|QUn|3OV?V:w'vOV27t}oKZ,w_?qeKRt@/:tnxgI:YfU7XQjhI,$N%kUMYEkpMz^nxfgC2{0_6OE3E,'_o1rL)Z0sWKEE5.vYuX$J3BvQc,3MkH'r[Lj]P0W)%Vtp$ZVZ`)M>|,O*qnE#{`A)8oz83XlIRghL0J=>',$?Ip$+F]=:?1Bv+yKNM'Qgh)Lt5#,&G]35cM0[Hk|hj[d&nm3r7NWR<?(,*s3L2.0UE[++lpJ;31g$q|H|yQ&r,7]4c=9:[%+iw51[liiIm#>Ag@BKt,OUMo#|/_pLaE_SJu*/))J~ZOfnF9,$OPCH<Gm%OZMiN9{q$_NRnhc*ZNt%,%a9GlPdT5z$[i8~j'>/Mc4h@M/u|u,($K(s|V*I*G?&Fzk?oobzktr;?m1|,.|j4A{.qc6SIMySc_dsk|^fx_=q0;,8Vc1H6kGL#g~kL)x_juLH<PJ62sY(,K<o(nnsJjAx'.RP#+Zf^0r=r+j64j,o}fJ:rTY5P;kIK'fwzz=}JrQ~?pX7,$X4x8$dY##llD}kgSpAeDC7XC=1B5A,%~$%PC0U8_8bGW.fnE7'6;JJ3(1q:$,(R]>OwcH*^|jk*0EujrB$0ic4_S;{K,/)zG>6.j&_1={<Htck%M*7Yi)Gl/A$,71EB^p`;uPLUGY`Pu1r[CEQRQ_)0km"⟩
def data32 : Table := ⟨32, 9618470,
  eval% decL ",'O3dGn9),/m[.6F1=J,h~Kt^kLaR,%Ik6pGI&nn,(kvx'Xs'/i,0T^yJRe#qr,96=l{szJsE,E'o|{SsnEl,T.9<xqTC9g,g#xrMG@TW?,{2_VOa&({I,$6c9&oc56l6,$L^Qe>sc9Gs,$b|keJ80?qp,$vgoR.w?yiH,%.*O/lYXGB>,%<CJ|$6Ma3Z,%G'}<8F_m*@,%M}ni2zZY;O,%Q.8exJ8Aq0,%PWZ#nzBb(W,>5?*2&xdwa_c,JNmzR&s>3Mz&,]5O??lI<1%d:,vR%t=d.e@62C,$@HwxzdNR.1W<,$svwrDLeT;jh{",
  eval% decL ",(O2IN'cQUFb,'}YX*5Bt5@^D,9ZL4n)/(*7%J,VaFqL2G*O=wl,$'RUwItSDWCl%,$ckVcPdwA8By&,%M.eyO1Wty{3A,&<q0kLCF+&RZ%,'*p}]bAeR~;6t,'r4sP@N<u|U|;,(Sbb]Q(^[h=6b,)(=$^aPG_7G~j,)L)uCwo}Tmwln,)`JnXTT6yxuR|,)eaQ|fC_Rc}*I,)]}MJ`OiwhDv$,)J/2B>7QN1<$H,).1p1cD=?DkV`,(e=j5'A@5z#FV,(<b.`&zhj1TJ=,'lAldpd~~;pam,$4PWlOs}up/q[_A,$^>_iO]2BKw>ST=,%;APQVc@nW3#POi,&*%p]@t_[TK$9n&,'5/J$Hwm8qI:`Z[,(^ovAe*bNZqiN@<",
  eval% decL ",,DT[nn(YN<iV%=98gR$:HN7bT,(|/;h5H*f}u*:8waOHBf*<0T9,QY+7Q`Y>W(H'glo0JXuRt.g8z,(kM]?ef7rm>mW?HjB{Mx<h]%*h,3NsA1}h1aHxwIBkj/_a1y^BwyH,:sn2Y)#LcKD/]'2^Ej=]<dv+7;,hGo~+|t`o;wf}gw?^lGduYVtx/,%930nM|sE9T;{53`z_FX2}(>SXs,);Uw'$]GNZL/axdh(.x7+J;4Jn`,5[W'QO{vQmRk;G?_Z/F7cf4P<.>,O7T55GB?e}@)%(v9{%>W%:W$`yz,$2o}F~Q0P|*PzJx.X3r>Wy4cf^nl,%ep7PL%@Dw7T:ml.oN>/_rf(8FtS,)4tFKH8<[))6=V~[bPS$z:Oq#b&g,7:est=.]wtUlR[k?@@ci8}6j8pF5,FZY~@8mCw2~|v~.tH[nNS_9V;r2L,fE'_gOQunUUq'Y03U6X`=X9pzn3s,$M)@W'@U(Jieg%ri[veuaO[UNon]N,%s5+.Qw<rAgWUH6?;|Q++=:0f{q(G,(^LL6I>GJ'rJ}sH|~TEM$fsbXVn?/,/wXv.}udWSSC{_2e7))^+ZMrW#k$2,9k7LOip`SBp'Ghy3hl0~cUAvQvak/,LC>4t`Lw0~{|X#@XQw253(0@G*rhB,na]>?08[GZiN[FQE:%^~N(#pg<y)k,$PgvVso72~0'&TwGFn?&by3kRWvyG],%ba*&DA]qG=E`?W%Oc8dld4;ygL.gF"⟩

def mix (t : Table) (n : ℕ) : ℕ :=
  if n = 0 then 0 else t.front.getD n 0 + t.fill*t.full.getD (n+1) 0

def joined (t : Table) (q : ℕ) : ℕ :=
  ((List.range (q+1)).map fun i =>
    choose q i * t.full.getD i 0 * mix t (q-i)).sum
def cell (t : Table) (q : ℕ) : ℚ :=
  2 * (joined t q : ℚ) * t.u / (16 * (t.ref.getD q 0 : ℚ))

theorem exactMix (t : Table) (q : ℕ) :
    (joined t q : ℚ) =
      partitionCost q (fun i => ↑(t.full.getD i 0)) (fun n => ↑(mix t n)) := by
  unfold joined partitionCost
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [choose_ok (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  simp [nsmul_eq_mul,mul_assoc]

theorem fillOK : costHole 16 ≤ data16.fill ∧ costHole 32 ≤ data32.fill :=
  by decide +kernel
def rates : List ℚ :=
  ((List.range 18).map fun i => cell data16 (i+10)) ++
  ((List.range 13).map fun i => cell data32 (i+15))
def costs (w : Row) : List ℕ := match w.cap with
  | 1024 => eval% decL "$$|}?,%OVK.,(;.dM,./1.b,3}Wb*,;6N3i,Ncmj>,P%snJ,PhnEl,QT9)[,OMR_&,KNZ3',Essn_,?Bwyh,9;@V(,3T'HE,.y5Gk,)L59a,$n$|j,&ulP2,'xMm4,)/M}k,*T^G},+c^Sk,.Plos,.i;wO,.JNo1,+axz8,*OZ}>,)0dC6,'j(~>"
  | 611382492 => eval% decL "$$~7O,%OeAD,(;d;P,.0[VP,4$gv4,;<<9Y,NpjD7,P7G[.,Pzice,Qidw*,Od2Oc,Ke/QY,F+vIk,?T=jc,9Ia=.,3`)Y+,/%8MN,)QeH{,$nAQr,&v]nO,'yiSy,)1Fel,*WE~N,+g8}P,.U5aw,.n;m_,.Oj55,+g:CZ,*TVOK,)5(c=,'mcy6"
  | 2056437386 => eval% decL "$%%#g,%P)x5,(=+.t,.4.&A,4.:Xl,;I~i[,O5RKA,P]9@>,QKJaM,R@LRr,P=cwD,L>KW1,F^e7F,?~he=,9m#%Q,3zNN*,/:Nwq,)_|vu,$o%1?,&xZZL,'|pZj,)5xWB,*^sA(,+oi:*,.`^YR,.z3J_,.]H#0,+svkF,*aFoq,)?QG0,'vF}3"
  | 5333738689 => eval% decL "$%*qI,%Puc',(@94*,.<#(s,4?>{=,;j@`+,O|l#M,QW`q5,RTLlz,SWc|`,Q[cox,M]5%y,GtYgb,A*2{{,:c~ir,4_+Ra,/hT0(,*#*xV,$p[n:,&}*j^,('q~?,)@AUR,*mi6L,.'D)b,.xcc3,/;_&9,.zZxj,.7>2m,*|rfB,)Wmm3,(0`t{"
  | 12148001999 => eval% decL "$%6f(,%RTc+,(F`#y,.LED/,4ctu3,<R/UW,Q_Dxp,SY37;,Ttzjx,V=r/p,TQ_Ag,PRrr<,JZH2j,CMJ?l,<b20:,64MQT,0sdK%,*kY;P,$svYW,'*K`X,(8XAe,)V<iS,+3E~9,.S5|C,/RC/P,/wy=g,/`{VA,.x@Gv,+`(%_,*4@Ux,(^Ro_"
  | 23265933138 => eval% decL "$%@@l,%U&H{,(Pqg*,.gq|u,5DBI',=gL}U,TLnUv,W#TYq,XwXlg,Z{NKp,YTS[f,UZ~PS,OJ@iC,GdHsX,@;$?2,8{[|T,2yV<$,.98X1,$y7N),';fx&,(P|Co,)|%s0,+it7R,/Acz),0RK(u,1*2~H,0w:QJ,06iX',.r`+A,+;jn},)V*)K"
  | 39128479546 => eval% decL "$%@<8,%X9NH,(_iJW,/3.c.,6?AYz,?THG#,X[]Dp,]3gQ4,`*CUP,c8gKJ,bL`Bu,^em|M,W6O_9,N_<V/,F3=HF,=^eSD,6Lg'Q,0eH>i,%$[0S,'QY5/,(uQ1K,*XOHa,.aC`8,0UmM},2(>:#,2v)U9,2v2%p,2;Qoo,0p9hA,/'98f,+*^x'"
  | 55336026449 => eval% decL "$%/zG,%[%<t,(m0l0,/XF2E,7<XZ),AJ8Ke,^)/FT,bkKY2,fvTJ<,kGIPa,kOvQw,h0&Vt,aDYx2,VysgD,MBmVs,CH*mK,:ooOy,3rq3C,%+y=E,'hrrf,)@UR1,+9HN>,/_Sp/,1v(uk,3liqq,4|L@T,56i[+,4a2>_,35]5c,18<C%,.|L>/"
  | 71761947897 => eval% decL "$$i6v,%^FDy,(yjtZ,/~2({,8;.S3,CF@j^,bkN;1,hoJkX,nFE`[,tO+Zy,ud4rl,rxG'G,l%yAO,aj.7h,Uz{A4,JIsd|,@;Wg4,7o%[{,%5*7],(#=3.,)geEx,+w?~=,0cwg{,3F3VB,5e~3@,7@0OJ,7owiO,7N]eQ,5{g7X,3nUZK,1<SsH"
  | _ => []
def bill (w : Row) : ℚ :=
  ((costs w).zipWith (fun v x => (v : ℚ)*x) rates).sum/10^12
theorem fits (w : Row) (hw : w ∈ tightTable) :
    (costs w).length = rates.length ∧
    ((costs w).sum : ℚ) / 10^12 = (part true w).v ∧
    bill w ≤ (133/10000)*(part true w).v := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def equalOff {w : Row} (hw : w ∈ tightTable) {price other : ℚ}
    (bound : price ≤ (part false w).v + bill w + other)
    (nonneg : 0 ≤ bill w + other)
    (room : other ≤ (4867/10000)*(part true w).v) :
    Credit.Cover price (part false w).v (part true w).v (two .equal) := by
  refine ⟨[], bill w + other, nonneg, ?_, ?_⟩
  · simp only [List.map_nil,List.sum_nil,add_zero]
    linarith only [bound]
  · simp only [List.map_nil,List.sum_nil,zero_add,two]
    linarith only [room,(fits w hw).2.2]
end Short2755.Primary.PairJoint
