import Mathlib.Tactic.Eval
import NewMean
namespace Short2755.Primary.Headroom
open Windows Credit Pooled Exit Continuation Coverage
set_option exponentiation.threshold 100000
set_option maxHeartbeats 90000000
set_option maxRecDepth 100000
private def b90 (s : String) : ℕ :=
  s.toList.foldl (fun acc ch =>
    let v := ch.toNat
    let d := if v < 45 then v - 35 else if v < 92 then v - 36 else v - 37
    acc * 90 + d) 0
private def decSeam (s : String) : List (ℕ × List ℕ × List ℕ) :=
  (s.splitOn "!").map fun r =>
    match r.splitOn " " with
    | k :: rest => let vs := rest.map b90; (k.toNat!, vs.take 9, vs.drop 9)
    | [] => (0, [], [])
def seamRows : List (ℕ × List ℕ × List ℕ) := eval% decSeam "10 )%Ko.zF7EG 'Kh3Af8+R, '>XK43@?ZF '7e6A&>nvX '8Y]edrlRO '56ZaqTkck 'J;MLuff7B %uY69Nf#?X &agNk.ymO@!11 1de#fYAY{0 .8(YJE^Y(# ,qw6UuP4Ss ,lo:Mw;:Gl ,nD)_<`{yp ,c90F7E%>h .6v31%znBZ )aZv;c#ySp +Kv:>?+A.)!12 ATtd<~}zR# :<OGB,Ysjp 9I3a8_>KDb 9RNGnjbSF4 9TvOkwCt6P 96CQH:,DA* :>K;z>kb:S 2Uq.1:$i~i 6Dvy=.xl$2!13 aq,Y}e'K6( RAgoM,y;4x PL%}(*F)VG Q)|M@MkT]K Q.TpptS^8N P==,{i$3z: RNOU+c^>0t B>kZ^c*+*5 J1>Dy$ijT0!14 $BT'gOKCpvd $%^OgWZ'9bz }cvSb@jC@P $#e8l%Z^r2h $#j,$NE,oyp }rRd(4R~b/ $&,?UHqPH's a[0>To5ZNK q0FVW9dvE0!15 %Vq;1ucMX.E $}}h#B1<kgy $v*|qaz5zS1 ${>A6}CE9W` ${DYzWRqx_9 $w;{=GxpA|g %#7Gw.ikw03 $?1Ek7#F#u< $]mQ^sYM&cA GJQuIFiC)R A]Xp6@D&9A B,NfkZ&%AG B&':q>wCIb A]=+HaL>j7 A3@oTmv;cu B^C37V(lLx 7xO~v?x0@h <w:g4(Tp&?!16 'j7&S.@&[?0 &fW8zl`l^%d &V=lUJ<E;|x &c=I$+#?+aU &cEF4au+mJX &Y}:A|pB;Ta &iM?{KhFclS %Ka>qyI3`Xr &'YZ%PXbnaV em5[NfG+;d Z`oYuP4%3Q [SKQfYMIk8 [bK^P#Jt[= ZxisV6{H8. Y~L^8u2p*H ]]UxLTT&RP HkV~/y*sfG Qr,=gp)Hpp!17 +^C]TRKtZo1 )mZLk[%M]BH )Ow17~pTb+} )jV'`rv}19Y )ja}EUM9|KQ )Y2<_h0W&10 )ssf<QZf:vR 'M$`x{fR9R6 (V4DQBXIY#j $=WPT}~|c+v $+>`(F3^{T1 $,o@wCm&7#= $.WF9j43o}K $,8N0&(kvIK $*FImiBDoQ@ $0##)1Yd{3@ g2e%r%$YkV w8L}JPQ1+X!18 3=9W=Q%k~`J 00)}q4HO@+j /UZn1KWwy*A 0/N6%Jge_BF 0/aA4qXrbLl /k8G8NWlkrO 0<uD/@'t0hm *yiF+/yiU3s ,t`MTWjpP*U %9QvIfu.lu& $wgEni(`X{Y $zH%?>|Czu7 $|L^P)$OEu; $z.?DFIt^YX $v[)LpR#v{g $~St>hK7'nN $>=nqI}:&?J $Z/x?w18(8z!19 >N4)SkMkGF1 93Z6Ee3(cI' 8/rz4+exf[r 9:>SREcZCkT 9:d<uQmYDLN 8ZWkK}J&hw4 9L[Y1L>/pg; 1qmhCYkRpVQ 56Lj]k05yR' &o;yO9jr42z &?B6{<=ZWMG &Cu;{puNO>l &HY)RYctp;r &D[w6yU[u]I &>3qU)`l_+N &KP{lnL8Bbe %83I|eckkht %hC)T}<Rm&@!20 P}:_YY=OxD/ H98Nrsr[564 FI=ga2p(W}c HQ$gM*k})G+ HQx~|M<#=To GC6'K:N|@d< HiB.5Ukeh'L ;cs3_Y2V1`S ADk}zytX4Z: )IG=B$j'4Mn (X=`2C[*d(# (`{o+C`kBH@ (jeFyM%{#FO (d/*s3'hb'g (WX2`]s3f+$ (nZ<|(pq`z, &i/[8{}RNq= ']R?SxRZ=|W!21 p.lg5:YH_49 ax<:ipj]|6] ^m+8IU/=:+C bXhV:T>erXh bZn&uoB`xb7 `VE#lq@,i|1 btL9L(m<7Yk KoAZOu<#spJ U;1veqHK5^< .X73PRR2u7n ,<++krGJ}TI ,Hr<Xxd=4O+ ,[px=+dORf[ ,Q,|{oHuJ~n ,<wtim8?w$, ,ahK/:29Au$ )9K3GNnxc8y *`XXy)ZN'`L!22 $ENA>PRZB0T. $.k|.fLT<(9l $(SDbXr]p*fq $07jkUqEX#Rp $0<;Z2kwxLzy $+g$=oIRW$|Q $0PfCRwuV<2x fq=5^>m4f7x v?[`XqErUS# 54?{J@NU,$B 31QN+Gny'$w 3FNGM{j<V_@ 3ji,Y/H2li1 3XZ;Z057Xzy 36%VYhK{{dU 3pNCe`yH~NM .5`=4)b)X80 0P+&U^PN1_)!23 %7~'3c*$/Tuy $o<A{)m+GjZW $fUDd@zoR>&1 $r.c9F4nfDDB $r8$[n#Ud`fL $l8|'2A]':wg $r:0z%F%(]>( $5:mHqKoMIR) $N8;1/<rC4wL ?Qa/kpi,g(~ <H~FPOBql$/ <k~7Rv6D<r( =P:oSxW{B:T =5?;H/Zt&Gm <U6br]BF~b~ =V)u.ah5rf( 4JBM'X&aZlr 8);(#41iN;p!24 &UXJ#wV4&T7# %y*B5;=xZJGp %jp]&_=y|*V| %~KCSp^~PbS1 %~^tZ%W4<pp* %ta(UlR9brZk %~1hjRD~vA5o $w>^8$sr95<J %D.nKtm'~YAg OMx~YR@E1G| Jn#~(7d|$Zj KIStb1(/$39 L^at>SU0rFd L4#%eqmWsHo K.&iq_FKY0~ Lc$qbs%^{r: >,xI?;t'7d) Cnv6m1hHEG?!25 (ZBc'K8pOBh, '`2bksHP_S^s 'H8R#B:<I[6< 'ink)_VGFTgo 'j7._*%2&V>t 'Xq^9SagQ2Y) 'h^KnL}2ii_Y &&;&#0@Mmsqp &g9R8|Jebxj/ hqb8&c(6)j` az2w@9}~Xvj bv^,(oPD[yp d}l:^5KtX.^ d=>>Q@g]nNq bU:cwD#jf{2 d}V&Z7>V?3a L~>s0W/2/*S Up?YBH9ML}h!26 +ge2h>z$r(VQ *?O7FhN]K3#l )v$7Kr5_f1uG *PABt{fsX+dn *Q'DE$HTY]tG *6YBZzp.sO7< *MG:IPq`pJ{9 'i96uYyxD_JP (qK:ip$rKeXl $2fL/Z'M/:eb $'Z^;N{_o591 $).J2:%4T^'I $,Wq1c.%WPcC $+RJxqVYF02Z $(g?,:MhXHpV $,MKPN_|qN)N d[Shuc^bcf, r3*`K6gzh}B!27 1O{2+X:wh(H; /A{6OCQ0;)?+ .caR<?=2^Ai/ /_VV?9$s=(zA /`q3lzZPy9%[ /5]4|wRn,=L7 /XIP1Jpyw3X] *Eb[Gdd/OD~Y ,(5P^X5>]<'k $jykHjP>PqjZ $[=WW7~_M8Sb $^]hN}vBF@;Z $d=YB<V/:Do9 $be*u6/zyRDo $^@Ead}pPeo< $czM9c$Jb7M' $*a=s=?F{H{b $@6sYO[~ZiZ'"
def extras : List (ℕ × ℕ × ℕ) := eval% (seamRows.map fun r => (r.1, r.2.1.sum, r.2.2.sum))
def ceiling : ℚ := 4114611/1000000

theorem aggregate :
    (seamRows.map (fun r => (r.1,r.2.1.sum,r.2.2.sum))) = extras ∧
    (seamRows.map (fun r => r.2.1.length + r.2.2.length)).sum = 279 := by
  decide +kernel
def added (w : Row) : ℚ :=
  ((splitWeights w).zipWith (fun v r =>
    v.1 * relative 0 r.1 r.2.1 + v.2 * relative 1 r.1 r.2.2) extras).sum / 10^12
theorem order : extras.map Prod.fst = Continuation.counts.map Prod.fst := by decide +kernel
theorem fits (w : Row) (hw : w ∈ tightTable) :
    ceiling < 6 ∧
    priced w + added w ≤ ceiling * selectM w ∧
    Shared.active w < RepairsJoint.increment w + RepairHist.endCost w + added w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

structure Left (w : Row) (r : Raw) : Prop where
  mean : (r.norm 0).m ≤ (part false w).m + priced w + added w + (6-ceiling)*selectM w
  high : (r.norm 0).u ≤ (Shared.t w).u
  fire : (r.norm 0).f ≤ (Shared.t w).f
  heavy : 0 ≤ (r.norm 0).h ∧ (r.norm 0).h ≤ (r.norm 0).m
  lower : (r.norm 0).h ≤ Shared.payAll r
  combined : Shared.payAll r ≤ Shared.inactive w + PairJoint.bill w/(4*d .equal) + Shared.remaining w

theorem bridge {w : Row} (hw : w ∈ tightTable) {r : Raw} (h : Left w r) :
    Shared.Bounds w r := by
  refine ⟨?_,h.high,h.fire,h.heavy,h.lower,?_⟩
  · linarith only [h.mean,(fits w hw).2.1]
  · unfold Shared.budget
    linarith only [h.combined,(Shared.allocation w hw).1]

theorem fromRepairs (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (raw : Row → Raw) (inputs : ∀ w ∈ tightTable, Left w (raw w))
    (rates : ∀ w (_hw : w ∈ tightTable), w.lo ≤ q → q ≤ w.hi →
      Shared.Ready w (raw w) → ∀ data, momentsOK data w →
      ∃ t e : ℚ, p ≤ allowance * combined131 q t e ∧
        t ≤ tier*(q*tape131 .equal w)+2/2^160 ∧ e ≤ q*early131 w) :
    p ≤ q * (limit .equal/2^127) := by
  exact Shared.close q low high p raw (fun w hw => bridge hw (inputs w hw)) rates

#print axioms aggregate
#print axioms fits
#print axioms fromRepairs
end Short2755.Primary.Headroom
