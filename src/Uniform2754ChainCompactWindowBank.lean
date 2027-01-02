import Mathlib.Tactic.Eval
import Uniform2754ChainCompactWindowMinimal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length.Minimal.Bank
set_option maxHeartbeats 6400000
set_option maxRecDepth 32000
set_option Elab.async false
abbrev Row := List (ℕ × ℤ)
private def dch (c : Char) : ℕ :=
  let v := c.toNat; if v < 44 then v - 35 else if v < 92 then v - 37 else v - 38
private def decRow (s : String) : Row :=
  let rec go (acc : ℕ) : List String → Row
    | tok :: t =>
      match tok.toList with
      | c :: cs =>
        let x := acc + dch c
        let u := cs.foldl (fun a ch => a * 89 + dch ch) 0
        (x, if u % 2 = 0 then ((u / 2 : ℕ) : ℤ) else -((u / 2 + 1 : ℕ) : ℤ)) :: go x t
      | [] => go acc t
    | [] => []
  go 0 (s.splitOn ",")
def power (z : ℕ) : Row → ℤ
  | [] => 0
  | (x,n)::tail => n*(x:ℤ)^z + power z tail
def check (r : Row) (a : List ℕ) : Bool :=
  (List.range 29).all fun z => power z r == (a[z]?.getD 0 : ℤ)
theorem ready {r : Row} {a : List ℕ} (pass : check r a = true) (z : ℕ) (h : z≤28) :
    power z r = ↑(a[z]?.getD 0) := by
  exact eq_of_beq ((List.all_eq_true.mp pass) _ (List.mem_range.mpr (by omega)))
def guard0 : Row := eval% decRow "#8r,'=,&U,&U,&f,%=,%5,%f,%5,$U,$5,%^,%=,$=,$M,$=,$E,&M,&f,$5,'5,$5,$%2,$E,$U,$=,%E,&M,'=,$5,$5,%M,&5,$5,$E,'E,$M,%5,$f,$5,%M,$5,$5,$5,%5,$5,$=,%5,&=,&E,$%:,&=,%E,&E,$U,$n,$E,$5,%5,&5,$M,$5,%5,%5,$5,$5,$M,$5,$+,$+,$5,%5,$E,$5,%5,$E,$5,$5,$E,&E,%5,$E,%5,$5,$U,'%Z,$U,%5,%5,$5,$5,$5,$E,%5,$5,$5,$U,%5,$5,$5,$5,&5,$E,%5,$5,%5,%5,$U,%5,$E,%U,$5,'5,$5,$E,%=,%=,$5,$5,$M,%5,$=,%=,$5,%%2,$=,&E,)E,$5,$5,$=,%=,%5,%5,%+,%5,'=,$5,$=,%5,%5,'+,&E,'=,'5,%+,&5,$%B,'+,'5,*+,&+,G$|,Q$d,K$[,I$K,E$;,A},;'r,$$],$f,$$L,$f,$E,$$D,$E,$^,$f,$5,$^,$M,$E,$=,$^,$m,$5,$E,%M,%E,$U,$U,&E,%5,$E,$$C,$5,$5,$5,%5,%U,$5,&5,&5,%5,$$K,(+,1$[,7$[,7$l,9$|,;%(,<$t,:$l,9$l,9$S,6$[,7$),1},0$),1$3,2$),1$3,2$),1},0},0},0},0},0},0$),1$;,3$3,2$;,3$3,2$),1m,.T,)D,';x"
def guardN0 : List ℕ := eval% ((List.range 29).map fun z => (power z guard0).toNat)
theorem guardOK0 : check guard0 guardN0 = true := by decide +kernel
def guard1 : Row := eval% decRow "#(n5@,'*Lo,&3[X,&3?<,&7n(,%)oM,%'M&,%7CL,%'6G,$+Vl,$%P?,%2n%,%&P.,$)qK,$*m.,$)cb,$(I;,&*O|,&35o,$'9],''+i,$'C2,$<`T,$+@j,$+Tv,$'_O,%)mp,&*oe,'&Mb,$'9},$'/w,%*X2,&'0^,$&~',$(9d,'*|x,$*8Z,%&fA,$0^b,$%V9,%(Nw,$'#P,$'$x,$%JE,%'$W,$&y$,$'>%,%&s],&&JL,&*n#,$:X#,&&?/,%*K7,&*9Y,$/jF,$0g0,$)K&,$%Wa,%%Qg,&%Km,$)al,$&dS,%%Es,%&`W,$&]c,$&Q5,$(9d,$&V8,$$h9,$$ee,$&FH,%%:#,$)o=,$&S3,%&2L,$(Xe,$%bF,$%3T,$)+6,&(wg,%&JD,$(u8,%&DZ,$%)},$+{`,'>Z?,$+ol,%&?x,%$~|,$&'+,$%<3,$&=z,$(SQ,%%_Q,$&51,$&86,$*~E,%$wJ,$&33,$%Q$,$&(D,&%0?,$(X4,%&.@,$%{5,%%D[,%&*s,$*Tw,%%^Z,$(=7,%.+S,$%VY,'%8h,$%P/,$(@4,%'M0,%'EX,$%I.,$%2n,$)r2,%%^:,$'EX,%&=j,$%Vj,%7HX,$'<z,&'hN,)((:,$%I>,$%6j,$&yV,%'/6,%%Vj,%%B=,%$(w,%%P?,'&z^,$%;m,$'%_,%%I>,%%Vz,'$+K,&'op,'&s*,'%JU,%$0H,&%Qw,$9#r,'$4<,'%K},*$1%,&$5;,G4k',Q1kL,K0J+,I.WJ,E*wf,A(w%,;$$A_,$B3Y,$2&],$>K#,$1`>,$)K&,$<Jq,$)@;,$/{~,$1>h,$&+j,$/pi,$*bA,$)5o,$'V%,$/YN,$2>h,$&'=,$)':,%*P{,%(|j,$+z8,$+yA,&(uX,%%y7,$(s(,$:hF,$%vR,$%wI,$%ul,%%u),%+[V,$%s+,&%qO,&%o1,%%n(,$;H4,($GI,1==#,7<>^,7=kq,9>xk,;>X9,<:u',:8X%,97E3,93XD,63R2,7.$S,1*s',0+5+,1+Gd,2*=6,1*I(,2)E?,1(KR,0((t,0'd;,0'B],0&{~,0&ZE,0&Su,1&Zv,3%lv,2%M|,3$g;,2$0A,1S/,.55,)'A"
def guardN1 : List ℕ := eval% ((List.range 29).map fun z => (power z guard1).toNat)
theorem guardOK1 : check guard1 guardN1 = true := by decide +kernel
def guard2 : Row := eval% decRow "#e0%XE,'czx(,&$?%vi,&$5$:6,&$PUek,%Ohbn,%?):H,%$C;>p,%7UE3,$eME#,$D~HJ,%K+On,%];'[,$Pf`8,$GD]e,$LiGb,$Xsir,&OBlG,&&1=E,$8yzd,'51r^,$;.A(,$)Ee<r,$HTsg,$`]Jw,$83@i,%*_x{,&AK^k,'YL~A,$8V<Z,$6*EU,%HoD',&5HnZ,$2Law,$YX0Z,'?mH9,$R{6b,%)4>`,$f*tp,$>gFY,%$'Nv6,$3#x#,$2oi*,$BF)8,%32MB,$0='F,$?`ez,%/Ucg,&VieQ,&;I%I,$*:OG#,&Z9c_,%1JoC,&*3;R,$+{lB,$$4@h`,$24:C,$<?TD,%>%_P,&?ii],$]T<7,$)(gb,%APsi,%(;8%,$''Y',$$:qD,$$'FOT,$%1r[,$8~k,$S#V,$$i=0,%D{.%,$$dt`,$${SY,%*@L),$EO9F,$8$6`,$Fq9*,$8nCC,&<mn6,%__(,$=Rxn,%%:|h,$I'E},$F[ac,'*ck%s,$IDxp,%%|{O,%K+Q{,$.6)},$BEi4,$&WL&,$DoEu,%7]|U,$(emz,$((qp,$^$)#,%M?_r,$)FYI,$;7/2,$+M`J,&EaY#,$C2NX,%*>DU,$/kxS,%>PmY,%*^wD,$gjEx,%7'0),$I}k<,%?N/h,$8o]b,'A^jL,$:Ny3,$IT)),%41.0,%5{dA,$<;Kj,$C7hs,$Jwm%,%6WL(,$5sC',%Q2|v,$828b,%)p6).,$7nBf,&T<Z',)M@)[,$;LS',$@v||,$>w&7,%:yOk,%7a[1,%=3%m,%3e'3,%962k,'>:~$,$>gnJ,$<MtO,%:p~f,%7?tk,'2Yxz,&P$Im,'?a9;,':/is,%1R62,&86|R,$)uyF<,'0DkU,'9R8y,*1+9<,&/|$|,G(pP3M,Q(&_Qq,K'k%z_,I':mq:,E&eXgp,A%wh*9,;)}s#d,$$Xg|R,$$0SQG,$$Yr?Z,$ZF&],$Ur3),$$BLlR,$SX+<,$f^|7,$Iw@n,$5rd;,$fr}Z,$E{HU,$U.ZO,$4+xT,$RupW,$h_7&,$9/%U,$Frc[,%ED(9,%CDt(,$V&9#,$jiq;,&EfTo,%4*Y3,$KVkr,$8JKp,$0g7p,$;fz),$;z_{,%:Hou,%V:On,$7)k@,&:UDr,&9uFI,%5RQm,$+BH#,(/*WR"
def guardN2 : List ℕ := eval% ((List.range 29).map fun z => (power z guard2).toNat)
theorem guardOK2 : check guard2 guardN2 = true := by decide +kernel
def guard3 : Row := eval% decRow "#(B~iy0Q,'9*tX](,&Li?Se4,&L<VxfT,&XfxB&P,%7jsqg6,%0d+*{H,%W.J/6{,%/j:5+R,$3*KejW,$%wC`ud,%G9eBf;,%&%/&08,$84bD.O,$4JU(.C,$7/E}l<,$+6<kw?,&1d}Q{t,&D}ufO$,$0<Ao#F,'/j:5+R,$1kkv)A,%;@LiH%,$4W~9p6,$/'Te<2,%4hs/s&,&5).XmL,'&b=(c<,$1LfV1#,$0<Ao#F,%4.%D}f,&1LfV1#,$/j:5+R,$+TMsLZ,':x]SPw,$2ee0IK,%.fTTn6,$=:uCW1,$'DRmCi,%($`i.',$0<Ao#F,$1)wArR,$&`_<8~,%0d+*{H,$1)wArR,$.CZ9`l,%/j:5+R,&'F$Pq',&;{Iv{j,$/9TKTS,&&b=(c<,%:J]]jY,&9xPU=T,$D5CS87,$;8;n8d,$5]nBEI,$(%st|~,%'ct_|W,&'DRmCi,$1U0Sw/,$0<Ao#F,%'#jC+W,%/j:5+R,$0<Ao#F,$.fTTn6,$(?L(jw,$0<Ao#F,$(^3IQc,$(^3IQc,$.9HMA1,%&@1Wg&,$8P;K;n,$/9TKTS,%+=MV^D,$2=a(o?,$).GU~m,$%wC`ud,$5PZXP7,&4+%'49,%/j:5+R,$4<IARR,%/j:5+R,$%M5&lR,$=cS>G7,(<@(P&X,%.fTTn6,%%$IDhn,$+=MV^D,$'#jC+W,$/9TKTS,$2}b1]B,%)MB+k^,$.9HMA1,$/9TKTS,$8PWD%},%$U(fwg,$/9TKTS,$(fEHGd,$+f$;3@,&&@1Wg&,$4+%'49,%.9HMA1,$+=MV^D,%(%st|~,%.fTTn6,$6U0Vz4,%)oB|&a,$2Iuv0s,%AKHP5~,$)MB+k^,''DRmCi,$).GU~m,$2^jrCk,%2q+bO7,%2*$sg{,$(fEHGd,$'#jC+W,$82o[b{,%*3C4Xa,$2q+bO7,%)F65gL,$)oB|&a,%/.=c:q,$2*$sg{,&0P6}i],)2CM4Xa,$).GU~m,$'ct_|W,$06aY78,%1IbpM%,%*3C4Xa,%(fEHGd,%%4iHat,%)oB|&a,'0cFu82,$(EPRE&,$1IbpM%,%)MB+k^,%*NLfNn,'%RyLPQ,&2<ffXN,'0cFu82,')oB|&a,%%rbd6D,&*NLfNn,(&93UuA,'*3C4Xa,*&'cj~v,&&IaP$p"
def guardN3 : List ℕ := eval% ((List.range 29).map fun z => (power z guard3).toNat)
theorem guardOK3 : check guard3 guardN3 = true := by decide +kernel
def guard4 : Row := [(0,1364777021237760)]
def guardN4 : List ℕ := eval% ((List.range 29).map fun z => (power z guard4).toNat)
theorem guardOK4 : check guard4 guardN4 = true := by decide +kernel
def guard5 : Row := []
def guardN5 : List ℕ := eval% ((List.range 29).map fun z => (power z guard5).toNat)
theorem guardOK5 : check guard5 guardN5 = true := by decide +kernel
def guard6 : Row := []
def guardN6 : List ℕ := eval% ((List.range 29).map fun z => (power z guard6).toNat)
theorem guardOK6 : check guard6 guardN6 = true := by decide +kernel
def guard7 : Row := []
def guardN7 : List ℕ := eval% ((List.range 29).map fun z => (power z guard7).toNat)
theorem guardOK7 : check guard7 guardN7 = true := by decide +kernel
def guard8 : Row := []
def guardN8 : List ℕ := eval% ((List.range 29).map fun z => (power z guard8).toNat)
theorem guardOK8 : check guard8 guardN8 = true := by decide +kernel
def guard (k : ℕ) : Row := match k with
  | 0 => guard0
  | 1 => guard1
  | 2 => guard2
  | 3 => guard3
  | 4 => guard4
  | 5 => guard5
  | 6 => guard6
  | 7 => guard7
  | 8 => guard8
  | _ => []
def guardN (k : ℕ) : List ℕ := match k with
  | 0 => guardN0
  | 1 => guardN1
  | 2 => guardN2
  | 3 => guardN3
  | 4 => guardN4
  | 5 => guardN5
  | 6 => guardN6
  | 7 => guardN7
  | 8 => guardN8
  | _ => []
theorem guardValid (k z : ℕ) (hk : k≤8) (hz : z≤28) : power z (guard k) = ↑((guardN k)[z]?.getD 0) := by
  apply ready _ _ hz
  interval_cases k
  · exact guardOK0
  · exact guardOK1
  · exact guardOK2
  · exact guardOK3
  · exact guardOK4
  · exact guardOK5
  · exact guardOK6
  · exact guardOK7
  · exact guardOK8
def joint0 : Row := []
def jointN0 : List ℕ := eval% ((List.range 29).map fun z => (power z joint0).toNat)
theorem jointOK0 : check joint0 jointN0 = true := by decide +kernel
def joint1 : Row := []
def jointN1 : List ℕ := eval% ((List.range 29).map fun z => (power z joint1).toNat)
theorem jointOK1 : check joint1 jointN1 = true := by decide +kernel
def joint2 : Row := eval% decRow "#;O$Sf,'8lZ%,&NjuY,&Q:AX,&bFG$,%<o+U,%43Ss,%d'iH,%51(L,$el>7,$;a*#,%eH;v,%Gy(S,$=LfV,$ZwUW,$<l#P,$Rf5@,&YW$F,&u=`<,$5g^*,'6:{:,$7u:W,$&AXQ6,$Gtyk,$h+>Z,$F>k6,%NT<6,&Z5_G,'I29P,$8><s,$6}u.,%]'Qg,&9PI2,$7Q8<,$Tpdg,'Juk},$_:7=,%8RsX,$$$PuI,$<}S1,%d6/],$8BG[,$9vPo,$=Pq?,%9/L8,$:x21,$I29P,%8pej,&JTqg,&Nv90,$&b2mz,&K%/S,%P6Zu,&QU.H,$i?Jt,$$9bwl,$SCnA,$=ncP,%>)DW,&>B$_,$bXxD,$;mL9,%>Xbf,%;?/),$<bgA,$;.^.,$g;*W,$=Rva,$1]wj,$1zi{,$;WpS,%?+#t,$SCnA,$;oQZ,%<K):,$V[AZ,$>9k3,$?EgB,$Vf]M,&V0'n,%>%9o,$Vw.J,%>j3c,$?cXS,$rRLM,''HH<t,$qTvt,%=BJd,%?~EC,$=^7S,$?oyh,$>V]D,$XL*u,%?35~,$=l^/,$??V8,$tg:',%@A7T,$?z:Z,$?gd<,$>;pT,&@C<v,$Z(@q,%>ax7,$>_rp,%@=*l,%?ko#,$vW#C,%?t(P,$Z`tP,%vvvv,$@4q@,'@kIz,$@MWi,$Zj2`,%MsU0,%MMMM,$@iDX,$A&*%,$i_BL,%@O^0,$Nq)d,%O2u7,$@iDX,%&p${',$NWD;,&^CtQ,)]yoR,$ABrq,$AUI5,$O*e+,%O2u7,%A@mO,%A^_a,%3HT^,%AYSx,'OkS8,$AwF/,$P0Jk,%Au@h,%Am)<,'3Y$Z,&`8jT,'Pi'l,'BBMl,%3gIR,&BLi_,$'A[Y:,'3n]@,'BdJf,*3z}T,&3~)Y,G&mbrZ,Q&H4cs,K&@5sz,I&$4'5,E%cp5C,A%3#R?,;/hAu6,$&X}R),$$Yrm5,$&5w*B,$$Z'>2,$m)<A,$%~c5N,$m3Qm,$$H[pz,$$ZRPW,$H_y$,$$HrOC,$$#:^G,$mL9;,$Z[ih,$$I5AT,$$n'oV,$HnD[,$mao{,%$#dpm,%mr@x,$$7r2Q,$$7xB[,&n*w^,%I+*(,$n9=r,$&'%QO,$I3<4,$I5AU,$I7Fw,%I;Q`,%$8us5,$IAbj,&IGrt,&IN&~,%IR3g,$&>:mm,(7Ai},1&gA<^,7&k)&d,7':X:S,9'fJyq,;(#H%:,<'^;^{,:'NP1H,9'S/7V,9&tg:#,6'2[O|,7%lvpc,1%Xchy,0%p.3r,1&*w^j,2%sX8O,1&0bLS,2%w'=+,1%b}}@,0%dG^:,0%el>4,0%g5y.,0%hYY&,0%i~9|,0&%tR],1&Vmp7,3&B>C#,2&[5:>,3&FCxX,2&1'IM,1%ETn[,.$X}R*,)$(<fp,'i`?|X"
def jointN2 : List ℕ := eval% ((List.range 29).map fun z => (power z joint2).toNat)
theorem jointOK2 : check joint2 jointN2 = true := by decide +kernel
def joint3 : Row := eval% decRow "#@x'XN&e,'GbXZ/n,&kr@sv<,&lKZ5t_,&$(^kkt?,%I30sV(,%=z8~rJ,%$*Qq6}6,%>yq=zs,$$+))|.9,$G9NgJ@,%$(cF8W*,%Yi4+kc,$Hx?d7>,$s3&2E{,$J$Uhas,$h(?PAn,&u|kUIW,&$?{tTM0,$>[s5y>,'?5=+Sn,$=1@wR&,$(%?qHak,$X]y<P.,$$+=X=Ze,$S:?)M{,%a%#rZG,&sfZ2e?,'Z4~Hrs,$=^(cWY,$>q<BTw,%tv0fe+,&=h[`6c,$?MF<JF,$i.)%~b,'Y]9+nw,$vX)1/F,%@f0P_t,$$L>Om3~,$G*.(:Y,%$$X^7TG,$?+3x^),$>@q#:',$Gt~uBz,%>dcD`X,$>L:SpH,$U)VXf3,%?h<BT$,&Z]aRUb,&Y7_K0f,$(OE#Z:d,&[J}azL,%[1yHnn,&[wl.1S,$xja9Q*,$$e0z;}9,$b2.u/s,$G$Svvu,%GKSSvr,&GquiT7,$yid}<3,$?fn}|F,%H=_Zjy,%@=X87Z,$?u4@[u,$AMQf<w,$$&OXS>v,$@&jI$_,$2YK${y,$2_e[b>,$B0h;G),%I1>10U,$_AM%fN,$A(Ta|*,%CJP$n6,$g6'*zL,$F?EN<:,$I[f+c.,$cP&'=N,&e(;DY0,%@s:mTJ,$e$7'E7,%A%T$;',$J4m.{u,$$&n*j9k,')Ey{a/j,$$(D'B;b,%B*Tk99,%JdqSMQ,$Cs*gpa,$I$V(QF,$Ahb7^b,$gAET*B,%FI)|nu,$Bojbe@,$Ay;tB+,$$/bt?#$,%K>.UN4,$B+j+5*,$GI9]F|,$CY;dr3,&Iwu]1w,$fNLu>+,%C.AqtY,$D:Z6Ap,%HC|p~4,%BkIAC~,$$2e0I]k,%FD=rKt,$hclFg6,%$$Q#Bu),$Ft`3:9,'I<]SBX,$GFqm8=,$hDdgo4,%Ruu:'A,%Sj%jeg,$Gx:GEc,$Ig$=yD,$w9v@Mf,%F:o0<*,$S7%Jng,%[eGuDi,$FhR.7:,%(SF6r5[,$T2&b(n,&l6WFVB,)ik=9JL,$Gn&zxZ,$IF>fa<,$VdWFko,%U8~?_`,%FZqD'A,%HE|jn&,%7Jva)+,%G/tBo^,'VG(RpV,$HuTK:r,$UX}5hQ,%Gc;t<C,%FLIa7u,'75mN*L,&k1U*Yb,'VjIJH4,'GMUU3+,%6un$T^,&FeDyu},$)#B{58Y,'6S.oJG,'G78f%e,*6l6A|;,&6F;E+n,G(6E8&YT,Q'Wl9E`:,K'HQ3w[e,I&|23t{#,E&S#}*Yz,A%lcW#_<,;)3)<r7_,$%36cXJO,${9khu_,$$}ilQrD,$~]Mc+9,$PWy~OC,$$vs1UrO,$QtH(ws,$ty_w+k,$$&9Nv8Y,$;uOnDG,$v;1#J6,$_iRopI,$S*Kwzv,$H3DjK;,$xVWrbi,$$79LTui,$<Kmd`Y,$T=JzI1,%aW_G{@,%Twy03Y,$n+O)v#,$nY1#Qr,&Ui;gh',%=Mv>#L,$V/#FLR,$%(RUSP%,$=cxNdh,$=lct%B,$=~oh}C,%>%DJ^o,%q=xTA=,$>3zOzT,&>I<x*@,&>`BR`.,%>am;M],$%>8)_+W,(2&c/3q,1%a?|tvA,7%jJ'S*y,7&6&1WaD,9&`+x*Jj,;&}]Xf}1,<&m't99X,:&iShjHW,9&u^rd2S,9&K(:DBU,6&gOMLn%,7%WI%Nz^,1%HTK44<,0%a0t%o3,1%ys{z59,2%jhRmeI,1&(D~IPg,2%tPrB4',1%cL}(BM,0%gLN}lT,0%kN&l4e,0%oQcNO~,0%sWJ$eF,0%w`8Lrr,0&9h6^pq,1&pLI]ht,3&^A.$~C,2&}PcyYl,3&jS.Kyn,2&U5^Z+L,1%d7E'yd,.$o'ymcW,)$8uLHRs,'tIDg0aM"
def jointN3 : List ℕ := eval% ((List.range 29).map fun z => (power z joint3).toNat)
theorem jointOK3 : check joint3 jointN3 = true := by decide +kernel
def joint4 : Row := eval% decRow "#H>rKp~>+L,'RslgIT#X,&$%p2]l$i9,&$%y09|41w,&$FF&J{GTd,%RdL8Ta{q,%Bm?ehDCq,%$EUl^{lcn,%BN%h$~}2,$zf5`sf<2,$@|)Z?]8e,%$4GK7{|lj,%Nq1cA6K],$Rz:mkxna,$o(wSI1j3,$R0=>K.dF,$_Ptv(Dzk,&m^>Kb;Qy,&$B5UGlL2k,$Bf#'7:#T,'BS1ZtI6#,$D%)U#6?{,$&hKxKk[f`,$aUXh8D)u,$z6V;=pb2,$PDixUJOV,%`A6<|]^9,&mQ|~>COc,'NGV*ortF,$CkO/u[>O,$BnG;wCEX,%mcmn'a:f,&CyoTl)Pu,$BXuB+[bN,$^j_[D;nm,'aR@p|E{4,$mcSik5e3,%B1vP~Qjq,$$<+*JPC*&,$@XHbI)S?,%j[8nZy8L,$BwGh*FoY,$CaCX?^$/,$@KiFF36`,%C=t.(&5%,$CkmX|Ot1,$On.?8fwt,%B`(ztcDB,&Myt((yAk,&bH~pg[Q&,$&nigKtE7&,&Mn~NnJ5g,%a_<Ze1n',&aR?8NE`},$$#0L6|r@S,$$HEk:t^H5,$_`?)}t)F,$@Mv@iOX>,%@ERx'xaA,&@=>G.Zq=,$l$L}A^e],$C4bUouZo,%@57cwR/2,%BkDLT4:',$C:X`d<W#,$B2_Bo^>{,$iYJW7g[+,$C@40paNd,$45)3iW^e,$47:]sB~+,$Av['GEA@,%@#Ssl}wa,$`Q*x?uQ8,$BM1^0#@n,%AN.H%=#A,$]X.|N=Ce,$@Y8L[nXs,$?w9sEzn},$_B%qvK($,&^Ol6u<'I,%Bww_u;a},$^c>*B5Wq,%B{AuN628,$?mld+k}t,${|`ZP=;Q,''F=c`5Lxi,${.6`#)q2,%B3=jU4@C,%?e;]x/KL,$AGP7=^gX,$?tINOZez,$BSYXN.Sc,$]WR_`~.c,%@Ue2tzw2,$Arl#M:Cl,$BUC9%R7],$yC+8.Y1/,%?[?fgc?Z,$BVsJ%.bn,$@:`ZV;i3,$AWe[NHbY,&?aY3(F{c,$^<cD~KQh,%Aq=H}(t0,$AAt`slh%,%?|G^=8&4,%B3}*MMRV,$x71j$ow5,%@XjU(o@Q,$]FI3|+Ee,%}##_]ROw,$@I#Cohb@,'?eft/Br(,$@:[.E%vl,$]]/0D$g&,%P8qn&CTS,%OhKX}r#e,$@)5=Xf76,$?YZXNH^J,$kmxInQ$n,%@_rjUt_',$P75&WIrJ,%M(x>]8Ms,$@O%Ahz+K,%&Sj&PSknp,$Od<]|{g2,&['Dq$xVe,)](XsMw[I,$@.Pf0u3E,$?]bM05uf,$NZNG~%LB,%O<*Kn0*],%@Vd+{qyG,%?wnjBXM^,%2:XV%m:H,%@Elha='J,'Nm$9lN^H,$?hX5$|>=,$O6gV:fvs,%@3^T5M(%,%@`wK2sCi,'2?EG|'[C,&[MM<]@bA,'Neq?Sy;0,'@=YN&#CS,%2GXKQ/AZ,&@ZAI?Wu9,$&jYltg`2>,'2T6V}:PO,'@I*}`Niz,*2KH~.#)?,&2Z79K)PE,G&0cgH0}~u,Q%`pa3k/uq,K%P8pFKP2m,I%4~&QL*SY,E$tb:;A..Q,A$NB0JT>sz,;*0v11I'sE,$%O*K3wKU_,$$#8l0t':P,$%.MPF?VFr,$$+RQ5@>of,$Q57G3e@u,$$|pQ8p5:=,$Pg8&}gP`,$v(%@[hEk,$$.NX<1IM/,$;|pCT4$1,$tz#gu_Gp,$a.43;NMm,$OF1j`2vs,$I0|`&J0B,$wNT/S#j/,$$P`<coU9w,$:i><[^rB,$Q`PrPet/,%_dY#|L36,%QuwOP+Mt,$hDWd)tBk,$cM*Gn.'b,&P^Q/$<US,%;%EWq=<q,$N|);T4>{,$%6E#ou:nM,$;YON4Qo3,$8}[E${Z1,$8k(N(2xs,%9*YLPgkn,%eO&/gDl@,$9e64qF==,&8diFt/9t,&8^~EXL?^,%9[DMW0%},$%9]G%PRmf,(.dEdNfcQ,1%HC:|k/&#,7%@%%Jv7Q',7%MTHz+K9;,9%X$W7?vVq,;%U@9/ybpI,<%5'eAl%by,:$zpL|_}r+,9$pCo5*qKl,9$Mup03sU+,6$MMx(M=TV,7vY<91XZR,1lEe)Zjuk,0o;Wu^O[#,1q6r]f^`],2g;9i)vr~,1hRYlYVlr,2_7tA;V&g,1Uunzh)u),0R^p?o2ov,0OFA&@1vL,0L.<36'.c,0HoaaOrL_,0EUUW4Xw@,0DwZ_p|$>,1E`x.Ty4?,3>E?3pnqx,2;BzpOW94,34h~0MkFC,2/;i<4_j`,1'e}esI+3,.$`N~pAXy,)LCek2't"
def jointN4 : List ℕ := eval% ((List.range 29).map fun z => (power z joint4).toNat)
theorem jointOK4 : check joint4 jointN4 = true := by decide +kernel
def joint5 : Row := eval% decRow "#+EKW0K0DS>c,'0gcs6@>WZK,&;i]3Fp;|%o,&:yEd;OERQ.,&AAJwOi(ySu,%.e%'LV4`[H,%(J]mz7XJRs,%?(G&*c.{@L,%'3(ioWJH_/,$/K*/c4{|t$,$(`yL^XT*Vz,%/YP*ni3YI},%/*]?8QtH3e,$/7yZCmhfH7,$&m`]eg0cU9,$+p;7_=Eofz,$+5[=`T9VAD,&*)jU<umB<B,&&:)JX`ONp8,$'jiwfZlt%6,''.R$s@0_n>,$)`WZjz.Qp`,$$8vwd[8NvIu,$.8Ixj#T@g*,$+gamtd5Y33,$$Q.x$Pf}86,%$'>vZyWg3$,&&7`cI)0pHo,'.BDqjb_mq',$)5oyc?%=xq,$'eB+]GkyP1,%'Cw5$g0KCi,&)/p|.^mt]q,$''FW&^VK;Z,$*v2?sI{S`X,'+X+wJV?HU$,$)%w|t`|ht?,%%bf(H;B]l`,$*W65;0>Mo?,$&}+zxPTO/o,%5pN3|tzk2',$'_PKtMg^GF,$(])m6K)/Ir,$'mltU|u0Kx,%(3|rm&}._=,$(W8(iauIu.,$%NZ}CY]BXm,%&}s>|%MW7b,&+T=7CY[6zg,&.cS]H[Z4_4,$$Imk94~Vy)%,&.Cq@f.wHc+,%*bc*DyLukj,&*##oj~=|Hi,$/8VH'8>EfT,$3e*$]=l`dc,$$gNF~$Pfq{,$&5yVb/D4EA,%&Yp`8Z=%~O,&'#']1AQl]],$*eSK$4vSpR,$'OGPO|nwLB,%'IXMK>'M;i,%&sm=y3(zBx,$'KW$x^{L1.,$%XDpFeJr<O,$5Un5CAJ[ck,$'GyO63]2.g,$%4rG'73.o&,$%3LzA5Sos(,$$y}K2}0_)F,%(:Wg0x*NR~,$(06:X@2MG:,$&4mzg3ie?^,%g{CzR$TSB,$%V<907p7pt,$$x<W#+HKjK,$(dMc8$>;[|,$$HbSJc8v7&,&>]*D&YQ)f,%&hYp3O.H#N,$*4=dR&u<J,%&eVC5{w9/X,$):^'zS+TCg,$${~3CitiiD,'$OZ=VcmgNU>,$BHt|@6%|~,%%PB_8bQw+N,%)hnZp|fy]n,$dFilongnl,$'K:N(4~OO<,$&(@$FS]4qI,$$i5EH.B[KS,%$TKhsiq2#},$$rMMm){j8?,$&%MO0E^@/6,$'CW=(AUM:(,%*?|&5?h9`i,$%~{]TZjI|^,$%Ic8#UPy(3,$$8U1ldKmqj,&(;xFP=Yji0,$Jb3|{j=qK,%$oO<?xji(s,$aD5nzP~2%,%&:.`YX0m@v,%%GO'v7CM)f,$)h>a2pn*XW,%$.m}J|KC1I,$%LzLgffG6],%)9b3&/g_q7,$$VeKzs81>4,''&]#d*4C_d,$$|y;RgOvAH,$%47[vz$YhX,%%_eUtnDdF`,%$gbcoTxI5<,$%KbW6tyxJM,$'Lp}n63NA*,$>XvN8~#9q,%fX63/C(_],$%[JKwUIAA5,%):PqQzWg~q,$$0vI=z;+wj,%$DdZA*xxf7Q,$$d3o'2f#Ic,&'pS5M)a+zK,)%[(Xw(g5To,$$~kl|'^}Q),$&`@lR=7t.X,$WdD/6p5m1,%t*1zf5e9#,%hai@gP:32,%%MHg#QVc_;,%%%Ut'JkWc5,%$2u$t5ZVe3,'S}l$EA{?,$%t>1QPzM1y,$q5oS>p8n5,%$ZUAI1(qkv,%Hi4V;S=3u,'$^aEh5~;&#,&%l)=8HP&>Y,'&8uQ>)n.t,'$4`#{{%IS],%$:$J4KkSh.,&JNF<Do2<R,$$A}`q:`4fs','n+rs>]FXp,'l3cv.(rbE,*$$U]IyfRP*,&Z+c=0<B5),G$/p4V|kj){g,Q|8VqS^7C>Q,Kwbc=dwDK(J,InZz1)O_Z[<,EeT6~L&yk3.,AVwY=}uG&Os,;$CR<tJ|o'{G,$@'7vm.G27d,$8AA<$G=yLF,$@<?k(Mmpdq,$/;qncKfbK^,$.G]+/j27oE,$;iuruOXgwd,$+zYv1CrP&',$1JYe8(U~k*,$*+EFScA;LA,$&:Hb|Vdrt`,$1NL'p@}Icq,$)BgAJq+<@t,$.:oe&OAJ)S,$%v=>:sHoIP,$+o$@WQm[Ja,$1mq62@LB:5,$&s#A7Fs$Bt,$)R3^L7gbr:,%)8>t~SzQcs,%(p:I'bqxZ|,$.JduJbmvs#,$28+dhuoC~`,&)>fQL[l[ce,%%v$CUyU@rR,$*IR[]g+4Qu,$&g3r*x[pU.,$%;b#3|w/b.,$'Ej)8`[UDE,$'IV0Gj`4<K,%'/(rp{~4:),%.N81r4%MCA,$&O4;T6s^W],&'1O1$gv+Vu,&'$BI_WU?u3,%&4I/+LfCgx,$$ZO`0fRxj#,($yPodhEK'd"
def jointN5 : List ℕ := eval% ((List.range 29).map fun z => (power z joint5).toNat)
theorem jointOK5 : check joint5 jointN5 = true := by decide +kernel
def joint6 : Row := [(0,69789539701845381888000)]
def jointN6 : List ℕ := eval% ((List.range 29).map fun z => (power z joint6).toNat)
theorem jointOK6 : check joint6 jointN6 = true := by decide +kernel
def joint7 : Row := []
def jointN7 : List ℕ := eval% ((List.range 29).map fun z => (power z joint7).toNat)
theorem jointOK7 : check joint7 jointN7 = true := by decide +kernel
def joint8 : Row := []
def jointN8 : List ℕ := eval% ((List.range 29).map fun z => (power z joint8).toNat)
theorem jointOK8 : check joint8 jointN8 = true := by decide +kernel
def joint (k : ℕ) : Row := match k with
  | 0 => joint0
  | 1 => joint1
  | 2 => joint2
  | 3 => joint3
  | 4 => joint4
  | 5 => joint5
  | 6 => joint6
  | 7 => joint7
  | 8 => joint8
  | _ => []
def jointN (k : ℕ) : List ℕ := match k with
  | 0 => jointN0
  | 1 => jointN1
  | 2 => jointN2
  | 3 => jointN3
  | 4 => jointN4
  | 5 => jointN5
  | 6 => jointN6
  | 7 => jointN7
  | 8 => jointN8
  | _ => []
theorem jointValid (k z : ℕ) (hk : k≤8) (hz : z≤28) : power z (joint k) = ↑((jointN k)[z]?.getD 0) := by
  apply ready _ _ hz
  interval_cases k
  · exact jointOK0
  · exact jointOK1
  · exact jointOK2
  · exact jointOK3
  · exact jointOK4
  · exact jointOK5
  · exact jointOK6
  · exact jointOK7
  · exact jointOK8
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length.Minimal.Bank
