import Mathlib.Tactic.Eval
import Uniform2754IncompleteD1InvoiceCap
/-!
The joint D1 targets for the 2,752 schedule. See Uniform2754WorkerThreeD1Schedule2752.md.
Read the target column of D1Schedule2752.py --targets in load, date, tier order.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open scoped Classical

private def decB89 (s : String) : Nat :=
  s.toList.foldl (fun a c => a * 89 + (let n := c.toNat; if n < 44 then n - 35 else if n < 92 then n - 37 else n - 38)) 0
private def decL89 (s : String) : List Nat :=
  if s == "" then [] else (s.splitOn ",").map decB89

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1.At2752

/-- Dates 2 through 28 with three tiers per date, in units of 10⁻⁸ µG. -/
def row : ℕ → List ℕ
  | 4 => eval% decL89 "$,$,$,$,$,$,$,/,$,5,%,$,),$,$,0,$,$,8,%,$,/,$,$,/,$,$,5,$,$,=,%,$,0,$,$,*,$,$,>,%,$,E,%,$,4,$,$,4,$,$,T,&,$,g,',$,<,$,$,<,%,$,$I,*,$,$Q,+,$,R,&,$,[,',$,p,),$,E,&,$"
  | 5 => eval% decL89 "$,$,$,$,$,$,$,a,&,%%,4,$,n,(,$,$H,+,$,%U,3,$,$^,.,$,$<,*,$,%',/,$,&?,6,$,$t,/,$,|,(,$,%d,4,$,&G,8,$,$t,.,$,%*,1,$,'f,A,$,)_,F,$,%d,1,$,&',5,$,3K,x,%,1),n,%,'t,A,$,(C,K,$,(|,O,$,%c,8,$"
  | 6 => eval% decL89 "$,$,$,$,$,(,$,&#,8,.S,$C,%,)0,J,$,/s,e,$,9k,$D,%,3v,z,$,.`,X,$,5(,z,$,?m,$],%,5w,$&,$,*P,N,$,6W,$6,%,;?,$T,%,24,g,$,4b,$(,$,B&,%2,&,O/,%b,',76,$&,%,;:,$O,&,u;,(f,2,ju,(<,2,C;,%5,(,C0,%h,',AX,%U,(,3Z,$@,&"
  | 7 => eval% decL89 "$,$,$,$,$,:,$,/V,$(,Aa,*O,+,E1,%D,%,`],'.,',$A$,+6,*,$/T,)h,(,Ww,&8,&,|X,(L,',$b{,.i,+,$;W,*A,),L},%_,%,v:,)/,),$3D,*{,+,j},'>,',~H,)e,),$J*,/],5,%.X,2U,9,$&B,({,/,$EE,.2,4,&Q{,>^,^,&3b,=M,d,$[H,0f,>,$MB,2H,8,$8s,/~,:,Xc,(9,/"
  | 8 => eval% decL89 "$,%<,%<,.#,&G,&#,/0,Iu,)L,xt,GQ,%^,$R',1U,%C,%v;,9t,%J,);0,P`,%Y,(Y),Jr,%V,%EZ,5?,%E,'6d,?r,%M,*ZT,UJ,%^,)+X,MB,%W,$r|,2|,%D,&<V,@%,%R,'?f,H<,%Y,&&b,:&,%L,&x<,D},%V,'t6,P[,%y,*P`,^o,&3,&y~,@o,%f,(8@,Nm,%|,0&k,$'s,'U,/M',$'p,'y,(k4,Vj,&J,'O6,Us,&#,&YJ,K_,&&,$^K,7f,%["
  | 9 => eval% decL89 "%<,&G,%<,2Q,'R,'E,3],$){,4Z,%37,$;k,&T,'be,Ji,%V,.%.,ic,%m,9#t,$aS,&K,8v9,$Zy,&H,*L#,WQ,%_,22@,}s,%x,=_^,$u_,&Y,:Yi,$bP,&M,(yP,P&,%Y,+z?,u+,&(,0y|,$6),&C,+od,f0,%u,1&a,$5i,&A,1l),$J$,'C,9)V,$uw,(*,019,zZ,&k,4gt,$VL,'l,?r`,%t',+j,??b,%|p,/3,4W3,$a8,(y,0%0,$QC,'J,*wo,$'|,'?,&`x,Q^,&6"
  | 10 => eval% decL89 "%<,(^,%<,CD,.#,*|,EZ,%u8,NQ,(FB,&vc,)<,2>],$>%,&5,?D[,%F{,&},bze,(PE,)3,kVm,)&),)],:%0,$dN,&L,K*%,&'9,'F,o(B,)&m,)U,i7N,(^E,)A,4V<,$Bd,&7,9|%,%@y,'K,A$%,&/i,(6,;SX,%&+,'2,@{#,&)|,(/,Ab4,&X6,*g,Q`5,'jQ,.[,@2<,%Yr,)Y,N7@,'Y.,/%,[e%,)^J,6h,]Fj,*+T,:c,IK&,'H*,1B,;lQ,&Px,*Q,4Xs,%Bp,)y,*Er,$/Y,'P"
  | 11 => eval% decL89 "%<,0;,%<,`L,6~,23,h@,(X?,uN,.k>,*{n,/N,>|M,%e/,'8,Zcp,(9;,)',$HJQ,10q,/u,$cH?,369,1U,Nd^,&^;,'m,t*.,)iM,)z,$da@,2Z{,0y,$lbG,3Vb,1m,FqR,&0E,'S,MN),($J,*.,[(Q,)kp,+o,Qt?,'Vm,)^,[D^,)h*,+e,ZJl,*VH,37,{$A,/@6,7`,Zg~,(mz,1>,x?k,/Gl,9H,$.Lh,2Uu,Gm,$0E[,3ZF,PI,kR+,.R7,=a,McX,*)H,26,?E9,'O.,0S,1*.,%)#,)S"
  | 12 => eval% decL89 "%<,=g,%<,$>],J+,>7,$PZ,0kk,$g^,8uU,5IZ,82,X[i,(e$,)H,$:#D,09U,/H,%}YJ,@4c,:V,&f|n,G'&,?|,{F|,*i~,*[,$on*,3ft,1D,&[~X,C[b,<o,&t0@,G<3,@5,kal,)uW,*9,l[X,.s',1),$*N),2d?,4u,x+8,.K/,0U,$/VU,2xV,4y,$&'Y,3lp,?D,$d`t,9wT,IO,$)yC,0kC,<2,$]m8,9j[,LT,$mXN,>.f,f:,$xW;,AD},zH,$D$/,7_],TK,k[l,2gw,=+,Ky>,*Q?,78,7<v,&U),.l"
  | 13 => eval% decL89 "$V8,WX,&G,%L~,mx,Um,%s),<y4,&#<,KQW,B]5,Et,$&7m,04d,/7,%?)j,;Ma,76,(Wuo,[}D,N[,*3u{,m++,Zu,$io9,44$,1g,&K;i,B?N,;B,)c60,c>E,RW,)wiQ,h[F,Wv,$K{3,2XB,1*,$=Ai,6tT,9P,$fuJ,=g},@Q,$P4t,64F,8Z,$pO9,>q_,A=,$Zpp,?1R,S#,%`}k,J55,fn,$d$d,:(y,M_,%Y7],JVx,mP,%`h@,O)J,$8v,%uYo,UHn,$_;,%(/Z,EC@,xd,$4Kx,<K?,MP,[S8,0xD,AD,??q,(k`,3y"
  | 14 => eval% decL89 "%mM,$.u,'R,'I2,$S|,$$?,(?x,SG3,'v.,mZd,TcS,Xt,$h0X,91J,5@,''MT,NME,D.,/(xg,$4KG,qd,1=S0,$K[H,$(3,&#72,@S%,9},({Pb,[GK,Kw,0t>t,$@+<,y_,/j(>,$:rZ,xl,%K#R,=}I,9D,$tBX,BnT,FQ,%[Hr,ODi,Sa,%7Xd,AwK,E5,%mO<,Q^w,U>,%rUx,PRX,s*,'#O>,e^P,$<;,%Ra&,HO7,j_,'[)M,da;,$Dr,&d8h,hSO,$|C,(Ks9,uUV,%i8,%{R{,Yv_,$UC,$bLW,K/W,h0,n)',6wZ,OS,G*],+Ra,:K"
  | 15 => eval% decL89 "'gE,%*I,)i,*[U,%mM,$n|,.J8,|aF,*D=,$Lys,n5f,rF,%jHH,Gd@,?3,)qj{,o7',Zm,5m2/,%'Y',$ND,70KM,%8BX,$ZX,'x3m,T#M,Fg,/#`e,$)5*,hK,8E'n,%;c(,$Zi,4iLp,$zh*,$Ku,&ujR,P#u,F?,%{<I,STl,YE,'.Wv,hG6,op,&$sI,QkJ,Vj,'Xmc,nmn,u5,']k},iwn,$F>,)gTy,$0Ts,%%p,'3e4,[z_,$7r,*[&x,$0#a,%7Y,)CnP,$.wx,%~G,+yie,$DqY,'>4,(/KK,u[5,%Et,%:/z,_i$,$1X,$#`F,>Bh,bd,P^p,1G2,Cx"
  | 16 => eval% decL89 "+n>,''c,0;,2?3,(95,&tc,5mS,%18d,1h+,&5?%,$M{E,$S6,(ViY,s=L,Zx,3m4},$qvm,$?X,GJ$T,'Jom,&(i,DSTW,'%D$,%qW,.spn,$+_5,i=,9gxP,%?d$,$WD,EWvQ,'%z5,%rp,;}3I,&&aA,%7x,)912,oP&,]+,'Zh|,o*@,y$,)G{X,$4Sp,$B#,'0+b,k<S,s[,*5^2,$?Zq,$KK,*(~`,$2NK,%/@,/sc5,$j7W,&;*,)a?h,zup,$ve,1'2K,$i^Q,&Tf,.x`2,$Z1K,'Hk,3%I0,%&S6,)YF,+BK4,$CGD,&^D,&q3^,|}I,$hl,$3Ss,F;U,v~,X]',5_b,Nn"
  | 17 => eval% decL89 "46o,*Sb,8/,;]Q,.Op,(p.,BF],&<AT,3p+,'`{l,$f2;,$n.,*LI2,$@WZ,t|,:TH2,%n}=,$y(,UdB0,)VVC,'K%,K>:X,(+1o,&S^,3I)P,$c8L,$0t,DAj5,&b>t,%Lr,]xMC,*HYb,(5+,I`Q0,(4U9,&f`,/t[D,$VJh,$1a,)`i%,$7w=,$H{,.KtN,$kH+,%'n,)/%<,$2sP,$@~,/dVJ,$}JL,%8~,/J*],$dl8,&7B,5UEh,%`vD,($6,/&Sc,$]:Y,%u~,6^'],%{k^,(BO,3MSD,%8El,)<;,9<{R,&RpW,.Xq,1XEZ,$y;h,(Ec,(p%U,$F(o,%RD,$|4>,Q&N,$9=,|zR,:vS,]c"
  | 18 => eval% decL89 ">7p,2Mj,Ff,I:r,5*O,.v<,U4a,(`;x,8iI,*r%i,%S4p,%jl,3Nv',&#$b,${i,O~it,(}ZJ,'&&,y[]6,1'_b,+%a,[0.U,*aJG,(3K,<~@_,&#?b,$~#,TC'=,({YM,&y|,t>rA,0@DS,*xs,T@G{,*<ew,(>),3vAY,%AVF,$dp,.@??,$hg(,%(|,2&V>,%UXS,&#<,+d/%,$at4,$yE,3KoL,%jSc,&4P,2|KB,%`o1,'P3,;Jf|,'2Wl,*$&,3+[/,%Wss,'5Y,<Hhs,'S#?,*H@,8$dH,&O~5,+=/,B:@Y,(P*),2%P,5WC_,&&80,*.N,+%/m,$m{u,&GM,%l(g,[)L,$U/,$I7_,@@r,l^"
  | 19 => eval% decL89 "KE],;'y,Zz,_MQ,?o`,5T',sT&,.[4T,>b+,1u8G,&Y>s,'*u,=[:&,(VC%,&Xr,m18H,/Jbe,)zO,$JnAu,848),1ZQ,lz[%,/X?1,*/U,J`n7,'~jj,&;:,k}Sk,.C3|,))_,$6gR*,5F9u,0EO,ZS=+,+kS[,)EL,9#{r,&Fsh,%O[,1050,%F.@,%sc,65'3,&R8c,';z,0BxL,%:YF,%_z,7rb5,&kJ:,'K&,89?u,&~6U,)0],C:g+,)KT^,.uv,7+W>,&gSv,([C,DjMs,)]1{,.~h,<hwW,(/u;,/Wu,L'9L,+&GK,6%I,8`uN,':87,+_O,/;7l,%=(5,'D`,&ZKB,f3+,$sM,$nY2,EE<,{J"
  | 20 => eval% decL89 "c++,J_X,$&2,$)7',Sl),@k;,$P&h,5WHh,FgB,:N}&,(7~r,(u(,N]ju,.p'L,)AG,$=]Xb,6UP4,0_j,%4G)J,Cc&L,9#a,$*u_H,4.5G,.{h,b|&*,+T}i,(N8,$7DYZ,40ur,.dD,$pff#,?`2',7B1,lB'r,1E}T,+xp,<=c;,':*k,&*B,5#?D,&StN,'*n,;GU;,(4mE,)#M,3RNY,&78>,&[S,=U|Z,(VSd,)6|,?'k0,(zbF,+Li,M=?J,.BLC,2<#,<9nh,(K]|,*[l,Ne_R,.P`i,2DP,DXyT,*?c=,2I0,WT1a,0S.|,;0t,=|5k,(jj],/QS,1q2],%qSk,(ZL,'G_0,pZ$,%93,%=Ev,K^p,$41"
  | 21 => eval% decL89 "$&~J,cFy,$bM,$cLv,smi,ZFB,%GQN,C5+J,X_e,Gx5o,+z}),.m9,xQ]<,8vvo,1^m,%A#N2,F<AF,:sU,&d>zT,[P_Z,H2c,$`gc`,=()g,4Zw,$7ztQ,4l7Q,.xm,$x%NI,>:0w,4u@,%NbBg,Js1$,>lw,tD#Q,3ku|,/[T,Hp9O,*#x2,(*e,99vD,(%JJ,(Zd,A/]E,*F&V,+7v,6~0S,'Li/,'l{,DgUv,*s^Y,+It,FcNQ,+T%/,0=k,Zx+J,2gO[,76C,CmB*,*ceh,/0',Z<q*,2CF4,6`/,LLPy,.xY;,5Rb,hE@u,4|E`,A8C,BrGE,*SHT,1I_,68_(,'@%#,*+u,(#$W,$;m|,%UO,%`%S,aE&,$E["
  | 22 => eval% decL89 "$[97,$0Oe,%h{,%blo,$Mvq,`LU,&tQX,F/t*,^so,H8<$,/in^,0<4,$4eF7,?K/6,5K_,%t;ps,Peg9,A:r,'O9`=,k`o3,Q'W,$ooH<,@_Nc,6Yk,$SRUD,:+cs,24=,%L}%O,G{gi,:p',&8'W4,YZy$,Hv4,$05}v,9@(*,3RG,Pvn*,.R[O,)t7,Db(d,+ZW1,.<?,Qq(u,1wnu,2v/,;y=v,)DiR,)Z{,MD>k,0(i`,0Ey,OycG,1.>Z,4(q,kZ/?,8[j4,=K:,LVB7,/bxd,2Ae,dI2D,6?m+,:`H,Tr.S,2;N),9;O,wdvc,;Mm<,Gg2,GO~x,.VqZ,3R2,95w{,(dW2,+3s,(]PQ,$jaH,%xW,%|mt,yZR,$WS"
  | 23 => eval% decL89 "%UIX,$u3@,'Xt,'C(W,%OjH,kk>,)Db2,M3US,miq,Mr|{,4AE8,4ei,$n>W`,PbK6,?k*,'33X+,jICm,Pu],)%qHU,$3fZ|,gCB,%?t{h,KEsM,<~<,%R/L#,JRFz,<a<,&vc&8,a>xj,Jgo,&kc+N,lRdR,V_o,$8=uJ,>F2Q,7AM,[w=@,1w=<,.Pl,KiR*,0ZgR,1#Z,SGs6,3`?G,42X,@Jvb,+TU{,+V2,PVIc,27RX,2/(,WYR<,4=hQ,6~W,uDYU,<{Zh,A;q,R24F,2?og,4l0,gv7^,8RIP,<;p,WX&3,3YBc,9d7,{'z^,>XII,HE`,J(/>,/ePL,4/A,90kD,)Ky|,+6f,)9wK,$|PJ,%kD,&@kq,$'AE,$Pj"
  | 24 => eval% decL89 "&r2N,&$p},*=7,)ddi,'%WQ,$)$d,/%tZ,^&$r,$:5#,[jff,DCod,F[q,&tBI1,$1WB;,cQ@,*LV`z,$Lp~Y,x0F,.08.Q,$rJ.<,$41`,&B#g=,a3Zy,JwZ,'DW6@,iLyz,O48,(mkqy,$&UF=,`>u,'UP7N,$$;^X,e$),$9En0,@Dux,8}D,hkJ&,5kQ},1>9,LF)p,1~n3,2.a,[]?*,81td,8=$,C)G*,/46o,.u:,T<hm,4v4d,4@n,^kdF,7YV8,9rs,~]=H,B#Oi,EWB,S`/(,4^MU,63$,j6Gn,;YeC,=u[,X#:R,5hJG,9l*,{R]s,AIAk,Hee,Gh'G,0JvY,31V,8F%V,*$k4,++P,)3]6,%'(6,%TB,&>&f,$*}t,$E7"
  | 25 => eval% decL89 ")7Nb,(%G~,1%m,/m8B,)n1:,$;~9,5JvB,e_8',$F<J,^bww,Ngo>,S2Q,)+wO&,$w&=$,$11L,2%c^(,%^49[,$_Zo,5(Vsf,&Ch8Z,%'D%,'}kHB,$#vos,]|<,)^z5n,$7llP,gz|,*wWrF,$Pv9H,x?6,'tvQz,$2Ty],lgt,$<+Aq,Bn6:,:^=,t=#C,:$q5,4ES,][6B,9B>=,9):,fhMu,>>{Q,=uY,F/*m,1;`c,0[J,ZntQ,8c0B,7Na,hZ@&,=ZdR,>]L,$0mOU,J90@,Kk{,W>jx,7Br],7mO,l:XT,?0%a,?sl,W@xt,7m0},9t<,|JX+,CdI0,HVJ,Df(},0s.n,237,8N3T,*HZ<,*pE,(fpk,%&u*,%<|,&0*?,$/=E,$;C"
  | 26 => eval% decL89 "0'zx,+y>w,:8k,7[jo,1@r`,$BTy,AtvQ,hG'1,$`Py,]rg6,bcS:,j|G,.+aEW,&)f4Z,$m;q,86Wl:,'*e2H,%T$v,<+N6E,(%.DE,&#fq,+)Vb+,$d08O,$%as,0?(iB,%8ybN,$Cc;,/u~0H,%3mkd,$B/B,)>+Bs,$WmQM,$)3h,$DN&H,G(C4,=ST,$G~gf,Hn/U,?.=,wB]a,EFnB,DE@,||WF,J8J$,Hsw,K]gn,4enk,3W$,eOS^,>Gev,<:V,x$y1,F+MA,E<o,$C}JR,UGnr,T6+,[*57,:^WU,9t[,ptPY,C@yh,BCN,YTcP,:.3h,:@V,zXYM,Fyb{,H/w,B]=7,0wh6,1&8,7et;,*[mn,*PB,(/MB,$~>+,%$U,%kj(,$*PY,$.l"
  | 27 => eval% decL89 "8)2*,42<S,H`',CZai,:9Bl,$@$2,TqLU,hL3K,%)9+,[IM4,}j(F,$3#x,1<HwG,'TB=_,%`;[,?{|V#,)*(jO,&e+%,EP]9l,*ST]E,'K^G,.bI]T,%3S.h,$>dG,2=q;U,%m'xl,$cIC,3|?1F,&/Mdo,$tV',*lfmR,%(N^Z,$GP^,$TS_+,N1SS,BLv,$v|wW,YyIS,KfW,$.85R,Oop0,McO,$L4wn,b@V5,_#^,Rm4`,9VqG,7_c,rz>Z,Fp[i,C@),$0q:@,Qk9k,N6K,$[hun,em+:,`c>,_vSy,>X7#,<H~,v3l&,H[dS,E_{,[?t~,<j02,;+r,zNye,I{bM,Gic,@?3#,0|I2,024,6K%h,*c?a,**>,'L$m,$vCt,$kL,%Htj,$%i),|w"
  | 28 => eval% decL89 "LpX6,?y/p,ddw,YpwW,HPUI,$R'M,ekoV,vD8T,&;k^,els&,$gSWe,%*65,8:>nF,*A;:c,'?=b,QiPKT,/[[_d,)KD},Yn/+5,1wuY0,*Xo_,4@t0a,&_}pu,%5dw,?/#;z,))Q>~,&dK',:+^q_,'Uqso,%ci+,/;2so,%r&OU,$v$K,%#<p3,_44$,MhR,%imRk,y+R3,b}A,$Mj}I,d>qp,`By,$Z1`i,ov]@,jjJ,]g.n,@cC0,=`_,$(xJQ,S%~),ML6,$H2u%,c%9B,Z@W,$v1Si,y*CS,nX3,dis/,Ch=f,?p+,{v%8,O0fK,In4,]2:q,?Tt`,;|u,yS.P,M:/Z,Gqa,=YZ},0ro:,/?$,4wz&,*c5o,)bu,&jPA,$lLW,$W;,%(|0,}PT,sN"
  | _ => []

def T : Targets := fun i j k =>
  if 1 ≤ j.val then (row (i.val+1)).getD ((j.val-1)*3+k.val) 0 else 0

/-- The subtotal at each load. Splitting the kernel computation keeps
the proof of one row independent of the other rows. -/
def subtotal (i : Fin 28) : ℕ :=
  ([0, 0, 0, 940, 8659, 54837, 257979,
    984605, 2819412, 7272767, 14647681, 28524289, 49510080, 82411895,
    131723431, 227207014, 338795943, 506556484, 712869415, 1038815986, 1575063920,
    1978735403, 2611987717, 3788163164, 5535686092, 7970677183, 10624998598, 16801375937] : List ℕ).getD i.val 0

theorem sum0 : (∑ j, ∑ k, T 0 j k) = subtotal 0 := by
  decide +kernel

theorem sum1 : (∑ j, ∑ k, T 1 j k) = subtotal 1 := by
  decide +kernel

theorem sum2 : (∑ j, ∑ k, T 2 j k) = subtotal 2 := by
  decide +kernel

theorem sum3 : (∑ j, ∑ k, T 3 j k) = subtotal 3 := by
  decide +kernel

theorem sum4 : (∑ j, ∑ k, T 4 j k) = subtotal 4 := by
  decide +kernel

theorem sum5 : (∑ j, ∑ k, T 5 j k) = subtotal 5 := by
  decide +kernel

theorem sum6 : (∑ j, ∑ k, T 6 j k) = subtotal 6 := by
  decide +kernel

theorem sum7 : (∑ j, ∑ k, T 7 j k) = subtotal 7 := by
  decide +kernel

theorem sum8 : (∑ j, ∑ k, T 8 j k) = subtotal 8 := by
  decide +kernel

theorem sum9 : (∑ j, ∑ k, T 9 j k) = subtotal 9 := by
  decide +kernel

theorem sum10 : (∑ j, ∑ k, T 10 j k) = subtotal 10 := by
  decide +kernel

theorem sum11 : (∑ j, ∑ k, T 11 j k) = subtotal 11 := by
  decide +kernel

theorem sum12 : (∑ j, ∑ k, T 12 j k) = subtotal 12 := by
  decide +kernel

theorem sum13 : (∑ j, ∑ k, T 13 j k) = subtotal 13 := by
  decide +kernel

theorem sum14 : (∑ j, ∑ k, T 14 j k) = subtotal 14 := by
  decide +kernel

theorem sum15 : (∑ j, ∑ k, T 15 j k) = subtotal 15 := by
  decide +kernel

theorem sum16 : (∑ j, ∑ k, T 16 j k) = subtotal 16 := by
  decide +kernel

theorem sum17 : (∑ j, ∑ k, T 17 j k) = subtotal 17 := by
  decide +kernel

theorem sum18 : (∑ j, ∑ k, T 18 j k) = subtotal 18 := by
  decide +kernel

theorem sum19 : (∑ j, ∑ k, T 19 j k) = subtotal 19 := by
  decide +kernel

theorem sum20 : (∑ j, ∑ k, T 20 j k) = subtotal 20 := by
  decide +kernel

theorem sum21 : (∑ j, ∑ k, T 21 j k) = subtotal 21 := by
  decide +kernel

theorem sum22 : (∑ j, ∑ k, T 22 j k) = subtotal 22 := by
  decide +kernel

theorem sum23 : (∑ j, ∑ k, T 23 j k) = subtotal 23 := by
  decide +kernel

theorem sum24 : (∑ j, ∑ k, T 24 j k) = subtotal 24 := by
  decide +kernel

theorem sum25 : (∑ j, ∑ k, T 25 j k) = subtotal 25 := by
  decide +kernel

theorem sum26 : (∑ j, ∑ k, T 26 j k) = subtotal 26 := by
  decide +kernel

theorem sum27 : (∑ j, ∑ k, T 27 j k) = subtotal 27 := by
  decide +kernel

theorem sumRow (i : Fin 28) : (∑ j, ∑ k, T i j k) = subtotal i := by
  fin_cases i
  · exact sum0
  · exact sum1
  · exact sum2
  · exact sum3
  · exact sum4
  · exact sum5
  · exact sum6
  · exact sum7
  · exact sum8
  · exact sum9
  · exact sum10
  · exact sum11
  · exact sum12
  · exact sum13
  · exact sum14
  · exact sum15
  · exact sum16
  · exact sum17
  · exact sum18
  · exact sum19
  · exact sum20
  · exact sum21
  · exact sum22
  · exact sum23
  · exact sum24
  · exact sum25
  · exact sum26
  · exact sum27

theorem total : (∑ i, ∑ j, ∑ k, T i j k) = 54029149431 := by
  simp only [sumRow]
  decide +kernel

theorem capped : Capped T (54113/100) := by
  unfold Capped
  rw [total]
  decide +kernel

end Stem.D1.At2752
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
