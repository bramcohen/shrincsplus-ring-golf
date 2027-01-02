import Mathlib.Tactic.Eval
import Partition
namespace Short2755.Primary.PairJoint
open Windows Credit ShrincsGolfCandidate.CodeW
set_option exponentiation.threshold 100000
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000

private def b90 (s : String) : ℕ :=
  s.toList.foldl (fun acc ch =>
    let v := ch.toNat
    let d := if v < 45 then v - 35 else if v < 92 then v - 36 else v - 37
    acc * 90 + d) 0
private def decL (s : String) : List ℕ :=
  if s == "" then [] else (s.splitOn " ").map b90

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
  eval% decL " +<cR}RZL H5:+>r|ZY %d`zL*qar5 ,~UC.I?J|Z >2ORO2G2MM ]P]0>ozVT[ $4ST6,~iRT[ %$FIoVW|9Wq &3%#3:ARJ57 '`]HfQX_Ii0 )Q4j|M*v#yF +`DMMJLV{k' /*Y^_$&E^6$ 1dN*Tc|@qT5 4K4Wx}5o{+g 744]PM(Q_wm 9pi**Zk>weZ <A[,U&mo`BT >VFEK<CYSXY @M}]{ZP{b74 A~t.wJe*ro, $R_9t`.YmNLP[ %=LmgM>QakMfl &G]nZ(f?IC,F' (#2;_E{Vz_h.A *>uJ^0@jO']48 .V:Lri3[%1c3a",
  eval% decL " ,l+5;t0vhbS 4(LOYRB~heIH pMdp;{XkDQ9% %9/}ora;RQkfS 'YLY,CRU%|N{n +%*M,NoFME/'s 0Q&0yR[L9Rmz# 5t:SG1t~Fm/5p ;wgb|OX|6sc'/ B?dK)}7B^:cKO HdxmlJW9^kS`) Nl|^H[|c;WRS# T=fm'yx}?7d*E Xy:ujL$d)qs7G ]Xh25WHcT%dqJ `0o+a.BC2P_]W aX4CK,aI1u(7: axohtP]`+hhIs a=(oqpTJAn`+f _gA4b_|F=Tj>: ]L(fh<':^fkU' (xD=`3@RuaXPFoz +@h(&MqltS~+_Kg /Wpc^g=^xhV<7:R 3|hOA8<^qZ5y]AO 9sqc/[SEj9ZLPW[ AgdNzms%u'Am@b?",
  eval% decL "  $)VI+k[pJGLc9sR+#I.fq)]5x 8@CQBDDhqoykb$r.X37bKjzab $r#leN,4WQDgMDvE[Ho[=Ar|0z ;7^~(Ekiy;8e3nr26P4wiTmO#z bh2xIYUvP,(T7M7k2mJ=hI3uV) $+Bd.=Z^2pTBR1WRhoZ~jPfi_E{ &N|4.q5I6KGHICUPoGr'#}@qzDY .n3u$?PIZ;/Pu{WnAreu%5Lhrr' CNy};4obZZj>n8x?7Hi65S[=*;9 {@N%)]]IB].(}Az5~9}Qz#zaxyc %QWxB2T=jTpsyT^Rf]QL0437pr'< (n^bo{$)wKV>HTg|Tbk<pp@LuUot 1jE}E6krbeF)54gt:__ciIXP`U_1 CMp<00JeC0,7uFzUPc[v/$2tlB<~ $*:#d5'uWG4]ntp5U?IbdC%zAp>BT $zLG>VrZ;.qtj[g+Ir({g?_C%RMMZ &a3%,.,})Olw[ooSDcgJR77yyoyLH *>W=]C#yEf)/aZSO(,NaI5v2({W/n 2?E83GH8xaR#KI6ch;b_%V}x(+[yE ?}rQll)lPX8oNLEDyVE0tdSj)@Nx2 Z,uyz&7Tu6TTB9d>`k5zzDArh.9>` $0RtdHx;Y%p1;TdDK|{BA82wxmRB2t %2UN%>;J`VsZ'N4UEm`Tb{&ZGt3SMg &}nj8@ah;<CfcCEiFh,BJ+X~C=[WB8 *=~,PR6kQ<_ylsoW%,iM$c@Q5ByRY^ 1.azgPh%V#R_;f:On`c3M~Z'{OTjRd"⟩
def data32 : Table := ⟨32, 9618470,
  eval% decL " '0C;P;?8 ,t;e{yfsx b;s$^_VEL %4I.2WS)h~ (8t9^<nqb* .Jqr8R:ig, 6;Yh.kkanE @}u:uT`akj NYiBR'}u;q _l4{<mR)x, r#[2&E690k $)O?lP6@.lZ $>AVu/4H)}$ $Q]Kr^9@h:5 $dQ)]#yk`M[ $t4fJAjDsP7 %%*3flo>0'N %/j5?e.;:&R %6&=^g]'C&P %8q|4}HdCH$ %8EIE7%FAeP :<CS#:=vk%t2 E0;[wZEQDkVT Tm:G(he#pQ63 l5V~B7).,92V $0yd)L[1zAuC_ $^ZQ5*@7jcEw]",
  eval% decL " 'uU+]yWLspj 'HcZ_KYE`kbH 67[>Uvo/UkQo Ox)FYn}LPAWa wce@)37iTyR2 $OBtL^DYP|7Q* %0tW<2FyA|8D( %r6^%be)WHk:k &Wi`8X4d%N|po ':5Xb^4O^NYp^ 'onTO?sl6<g'e (>v/Xi%V2bQ3x (]lw1v/:Pzf&i (nvm$*0Z#L8,i (sU1i]@5iq9JY (lhIXcg;i<F5, ([(^}8HOkbQZB (BAP2/IIrjr5] '~PNCme=up*/K 'ZNJ]f<lYcS>4 '5$Y],NY{Xkh) $#D`o#&6=6D4U(X $G_.Ran~sZ*1MDV $x9F$*Fz@,Ii.{+ %]}THA9#SPvlG._ &WmfrE~POhn}>tQ 'n}[w^?j^^]zM)h",
  eval% decL "  <F{~nwk{e&>ZF{f#mQ4+[jP7 'VhmfZH(#+f^e=h_QwY>,RP|} F+pVz3K+h*6fh@<bu#9TzXM+r 'ELINUVP;inoPW3#iQws.C~`?| .yy{7#apWes4PTO'7>2ys=I@wE 4TuJ%K>50]keUsTjJc/CXP(T9g V6~9Fc&v`Uk$o4;p3XsicHb//T $`rs*#$k}_N?cBsiexIRM,X79Mp 'aw)ww@.YIMtn%Z7h1Q6K@>zi}> 0J7i>V=Ou?4oDkFcBJ7+&0bTf]r CW$mq8)hLguKGO4c4`sv^#j*W^b qvTF+_Uu$o+S'zC[Mv}Zvd34_%s %#rhb4Lu^9pS98Wzi2nbebZ60P<t 'W:=@dkb=2_`fxL^U;H+Fzybd;vK 1PCu`1U]<Bx2_17>x?|a[2e47GFh <q[}0FDLEiCo?4rxdU1aL2:rV7qD SYx=T7#4lM_i%CzmUfKn=G1rHp13 $(M4};<ZQc2X=7KosRj}:9s`1E<j4 %+f={H)YWS^B$WqcHFw=#{w<Ya4Zm '.qzJC<Yn4g9_;ehsuE:O%NLU1#_| *}V?J0Dt,Yy8q{_v&$(DP$1xv#6aA 35]SI#^=Y[.q*CVTqJh`X4~]xa?jj @jM]B)U=qm8'YG65L+{7,Pr*MqrT[ Y1>FVmwSh`pyt/j4io8cCSUQ)h%q8 $**<W786<m&}xa2r_CA(?pK.?QLheJ $yUF'qNq7+g,5B8,q`lG{RW5.$r,~7"⟩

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
  | 1024 => eval% decL "|}'= %E=^k ($d~a +eGjc 2AZo2 98Bq, KsOG+ M1]:x MpM'| NXX9f LY{+x Hkg`L CKJ95 =4_yb 7Dukl 1uJ9_ ,Q&Fh )2=v: $fe=% &fDIZ 'e#K{ (qR16 *6SGj +@/z> ,)z>L ,A^93 ,#ofN +>Oe] *1`sR (re(P 'V*y_"
  | 611382492 => eval% decL "|~:: %EK8> (%=Fg +fo@R 2Dan2 9=zQZ L$$O: M@]T2 N%n*@ NmFl[ LotF0 I$Uax C_lKT =EK]{ 7Rk<@ 2$*h+ ,Xm_@ )7^5p $g#7t &g3,J 'f;[= (sE,F *93[D +CZC+ ,/5P~ ,FN>G ,(zaG +C[ar *6L^( (vxoT 'YYh6"
  | 2056437386 => eval% decL "}$}g %El,t (&]Q_ +j5y@ 2KxgR 9K9$b LBh+b Me:k) NP)1< OART} MFfKB IW3n2 D3%6[ =nU#[ 7t}Pv 2>Ze? ,lJ:< )DM[F $gbNF &i*#V 'i9^* (wj#W *?M2( +Kqns ,9>s# ,Q}PU ,62`# +Os5f *Atfn )%%#$ 'b~de"
  | 5333738689 => eval% decL "}*c^ %FX;l ()`Gu +qpJ_ 2]IXO 9jRA9 M+dLg N[v:x OTrOW PT)8A N`m?a Jq#fw ED:`& >qj_F 8hBu^ 2{6Uk .<~op )cUKl $i8$8 &mID$ 'p%82 )%nU' *Mqi= +_m/# ,PV_C ,mV(c ,RI/Z +m<lo *]MWX )=SZa 'vZf`"
  | 12148001999 => eval% decL "}5CS %H3&M (0sZ; ,%`Sl 3#pQ^ :O1ku NcF3. PUOX0 QlMHh S/=(p QJ=K* M[5h9 G{*Po A/)Nl :^bmq 4J)CQ /Cs.V *Ki*/ $lHA% &vLr@ '~;Ym )<&YU *mJET ,,;f1 .'QQ@ .KubY .5b14 ,P5.# +<aP. )r</Y (F}Li"
  | 23265933138 => eval% decL "}>fj %JXp* (:g;j ,@=(0 3^D)m ;_t5U QE[2: SnoAB U_<*4 WZ1~Q V9Gpb ROG2{ LVrQz E4Y]l >()lx 7+'gK 1A`CS +o1H` $qSiv '):&^ (:q_$ )`YGH +F3CR ,sI([ /#`8s /UeF[ /G>8F .dv22 ,Jey/ *uUaj );r<{"
  | 39128479546 => eval% decL "}>b: %Ma[[ (H4Z@ ,e?PO 4TX)W =EV#k UD5a( Xhu)r [TySq _U.w4 ^m@bK Z9H~6 T#7'J Ko+,_ Cd}rM ;VJw4 4bU1x /6&.= $xbt# '?F@) (^6V{ *:9q: ,9}TC /&w}v 0O|<0 1>>O$ 1>Do6 0a[~G /@R;, ,ZhMl *fwTj"
  | 55336026449 => eval% decL "}.fU %PEx( (U.`g ..Ba/ 5M~I~ ?3p~G Y[[ro _/.Du c).55 gCph| gL((Z d9&w| ]iM3/ SiCZ, JWN38 A(wM` 8skCc 279HA %#jZz 'Tx4% )&&(y *s:~* .4>:= 0B7u5 21D(/ 3<X]s 3P8|8 2}5>$ 1V~t+ /bIws ,T4sI"
  | 71761947897 => eval% decL "|idL %R_GC (bBu[ .Qv;3 6H^5e A'5x0 _/0|: dvEL0 j7%ph p&sCo q7D)> nVc__ g|NKp ^1i_T RnB+H Gk,U0 >([1( 5~n4i %*bPB 'kYH< )KyrZ +S1fj /4ZNW 1g~df 3}yYZ 5QJ@| 6#aX$ 5`L'1 47{tA 23*>f /fU(x"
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
#print axioms exactMix
#print axioms fillOK
#print axioms fits
#print axioms equalOff
end Short2755.Primary.PairJoint
