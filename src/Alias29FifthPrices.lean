import Mathlib.Tactic.Eval
import Alias29AdaptiveH
import Alias29FifthWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Windows Finset
private def d89 (s : String) : ℕ :=
  s.foldl (fun a c => let v := c.toNat; a * 89 + (if v < 44 then v - 35 else if v < 92 then v - 37 else v - 38)) 0
private def decL (s : String) : List ℕ := (s.splitOn ",").map d89
private def fifthFullNumT : List ℕ := eval% decL "&Pflyl}T@<,d5w'nx&;F,?+nAw;047,$=l{|.9Y<A,*U=(F^kF*f,ER&h*u$}Ff,$<dbelv08xQ,&k0`Yn/ZwV8,/*?P%;f1tp%,=e./7[B*qh=,^WI%QWP5|d^,$FO=TbUOcbYQ,%cIE|='O}'_9,(BDdr_WHss{_,/7[n:@]pmG0b,7~.k*/VyzXN>,GK.|/[)j2W<k,c$}jR8^]X:|=,$6$JxjW<odNM$,%%yOT]zgRty42,&Iz}O)lCDDOiM,(`N$(8yScl&sw,.;V7.87g~<[ek,3|IR$YwROFwNc,<~5z=86'<lz80,JB;S]q8xYYeOd,`F7zVXT<f5v:Y,$$Q6R;3FM){Euh,;=6}RSov/],''K|q1@O8p,$0N1'wv9@9,e|h'|k~<w,%*jg7Cp*aL,+.U&wZ}&Xd,@9=)Aw{L7y,u[_jsll%`X,%D7raiQKl@u,(blHkVgM_4V,1qYu+)7)Wk@,@PzlTfyvZfn,[9tmWcgU2rY,$6A3;d=[w(n@,%<IS$(?y;K_4,'3A@xuXFE&R8,*M0CXohX?aX%,2%sId>fY7^=z,;ALU^U(Mp0k|,JR5+CnYj;^9U,c{K?pq[x;_Sr,$0k%_~+8RZIZz,$n[ZhsIh5ME}y,%stl{}6d*28i9,'QP9nGF81Hq>:,)wnkxApWxm^m+,/XpVTQ%;9F'QK,5%qk|vY|&mE<2,.'IY^mDZe&F,$^&L'BGr5x},L5VT3&TDl2,37L@#K&&^4,)vsab(r6uq,(dpJ7I8Z2Z,.fiD}9*/;;,<GM`Ybe~%1,_|K+p*g@IQ,$Tx'~ky0ly~,&K_^09+(|aO,*><KNTS=]9d,3k5j?5$lu~J,ArB`v%RSj#s,[Oy:XBXQAS<,$/srI~Dj^3@a,%#Eu;(QIM=E(,&Q9/7IVEYG^C,(|o.nzRHw]w`,/&a~FLFm{B`J,5Vv^#Ak6u(Q#,?u~kw*wKlEac,P+Mg96Co%J`i,j7L.:fVHrS{e,$6o)E{6Cm0>NC,$nZP[r:&xfRh=,%jP9L/(YB0t;j,'5]k}/eMQqz:B"
private def fifthLightNumT : List ℕ := eval% decL "&Pflyl}T@<,d5w'nx&;F,?+nAw;047,$=l{|.9Y<A,*U=(F^kF*f,ER&h*u$}Ff,$<dbelv08xQ,&k0`Yn/ZwV8,/*?P%;f1tp%,=e./7[B*qh=,^WI%QWP5|d^,$FO=TbUOcbYQ,%hA9rJ80ogrE,(L_5UbX5@W)<,/LDYqF^_8bQ<,8LUfI(3;cTXF,H>bt6(`?m(r>,d[>uUDXKC/k<,$8t?#N*$H|V7n,%*~ty*JUdksgh,&RgTR}Y?X'I}v,(oM#*p+awHF.2,.TiN@}tE@XD%5,4L9;4&9}q<=fs,=ifLmI0u0(F4K,KWax'L<DS1L6',bDxLR{9whGu*(,$'_5c*.d$nTW}1,;=6}RSov/],''K|q1@O8p,$0N1'wv9@9,e|h'|k~<w,%*jg7Cp*aL,+.U&wZ}&Xd,@9=)Aw{L7y,u[_jsll%`X,%D7raiQKl@u,(blHkVgM_4V,1qYu+)7)Wk@,@PzlTfyvZfn,]6)Jwi+&3{Z,$8>Nys<FMQiT,%@@R@jH]t&7T,':k2j:#?=|c2,*Z|w6{93#I0n,2@v~|#()SY_2,;n`^)CNQVwXG,KE[&{[iK6<0|,eJ%$/c'cAz1a,$36}.#`N3$quh,$rYl{^V9}v29$,%zAGs#T;+03QH,'[hf24h`{6b._,*.#75VkW1:&KJ,/s(macm$G/~].,5NjhNngHApzHv,.'IY^mDZe&F,$^&L'BGr5x},L5VT3&TDl2,37L@#K&&^4,)vsab(r6uq,(dpJ7I8Z2Z,.fiD}9*/;;,<GM`Ybe~%1,_|K+p*g@IQ,$Tx'~ky0ly~,&K_^09+(|aO,*><KNTS=]9d,3k5j?5$lu~J,ArB`v%RSj#s,[Oy:XBXQAS<,$/srI~Dj^3@a,%#Eu;(QIM=E(,&Q9/7IVEYG^C,(|o.nzRHw]w`,/&a~FLFm{B`J,5Vv^#Ak6u(Q#,?u~kw*wKlEac,P+Mg96Co%J`i,j7L.:fVHrS{e,$6o)E{6Cm0>NC,$nZP[r:&xfRh=,%jP9L/(YB0t;j,'5]k}/eMQqz:B"
private def fifthOrdinaryNumT : List ℕ := eval% decL "$,ju%lc,<U&K'^,%0ZaIGgOT,DF{nCe_V7,%V1A7*o)Rk,1t7~UNHU/S,XoP^r0*ND},$~]<#QU}fz{,(b8uzbE1rkc,4{zR:QdnF|3,MLM28YIsIb?,$.$;Qxy3e<)~,%WK~&~^~DwC#,(ih*53FMm:o/,1R&B^SXHyt%y,?FP5QB|0/JC$,[:dMGMm>^YST,$8`]egayI'EE},%Iw;P%)$L:%kv,'dj~8~#Q>GaDw,..{Xj'{r*AwL},7N2DT&{V$Yp`f,J@ep0L?C(_G{v,xyqeer{m[}7iL,%:>PO]uhkZQt#<,(m}*]?%zx}9^58,5y?8^UgNs#:a>J,$,:+nAg,)lN#rp,VDnZ'PH|,*lAcj=Ag+,[hj%rW|[%,&&Q&{|J@'?,1%}_0'rq2|,Mr+U5&i]+>,$GUkf%j:u<G,&rBk/2Ax)zT,.x|qF%Pf%5e,:vouUWtng5/,WqVx+rM6Yxe,$=g=y$ghw{B^,%j0ELu^}xd8b,(ne5PB=Cs>]?,0x|B}`v4DgGy,<pJjGdkWb><V,S|<S^pE_M}o5,$%(]~o48{VEVW,$|+N{p'K7IT^i,&s*2zu1u9C=P&,*_rSu<Aw@WrB|,5g(Kz(_&2M`Fk,J;BTq46n>O[H=,$#j`wD:1qW]zA1,%cdpm:nWn{e`Cd,$,1VH5^,'86v8h,4G6^*^i>,%?.pWm(#w,4]]o1Bk3X,q]vI8&xFX,&A&qON@6R.,00Zi=w)fJO,FErP&SkCuM,$&.J=SYu&T3,%_w($5EV9c8,)Jszg/q'J.D,3n9=bBPMce~,EwpuktDitQe,lo2&e+li<w6,$a3w#WxvS]6{,&HNO0^Kc4::l,)iZ2Pj+o^Ut&,2<3sLoKe/c:#,>ZW4n{Ql~}bi,U~E?E1./8EDv,$(hWaJhw..tnh,%*ouS|48.8LXF,'CC<+X#Ams[K&,.Mw/.uFx>*gzX,;4tU'jNG8ofqH,^x5>23X<'ZoVE"
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 120000
def fifthFullNum (k q : ℕ) : ℕ :=
  if k < 3 ∧ 1 ≤ q ∧ q ≤ 28 then fifthFullNumT.getD (k * 28 + (q - 1)) 0 else 0
def fifthFull : Rates := fun k i =>
  Load.unitCap k * dyad (fifthFullNum k.val (i.val+1))
theorem fifthFullBill : tableCost fifthFull ≤ (2293 : ℚ)/10^6 := by decide +kernel
theorem fifthFullH :
    (∑ k, ∑ i, Load.price tightH k i * fifthFull k i) ≤ (230248964/100000 : ℚ)/10^6 := by decide +kernel
def fifthLightNum (k q : ℕ) : ℕ :=
  if k < 3 ∧ 1 ≤ q ∧ q ≤ 28 then fifthLightNumT.getD (k * 28 + (q - 1)) 0 else 0
def fifthLight : Rates := fun k i =>
  Load.unitCap k * dyad (fifthLightNum k.val (i.val+1))
theorem fifthLightBill : tableCost fifthLight ≤ (2348 : ℚ)/10^6 := by decide +kernel
theorem fifthLightH :
    (∑ k, ∑ i, Load.price tightH k i * fifthLight k i) ≤ (235737594/100000 : ℚ)/10^6 := by decide +kernel
def fifthOrdinaryNum (k q : ℕ) : ℕ :=
  if k < 3 ∧ 1 ≤ q ∧ q ≤ 28 then fifthOrdinaryNumT.getD (k * 28 + (q - 1)) 0 else 0
def fifthOrdinary : Rates := fun k i =>
  Load.unitCap k * dyad (fifthOrdinaryNum k.val (i.val+1))
theorem fifthOrdinaryBill : tableCost fifthOrdinary ≤ (2823-20998819/100000 : ℚ)/10^6 := by decide +kernel
theorem fifthOrdinaryH :
    (∑ k, ∑ i, Load.price tightH k i * fifthOrdinary k i) ≤ ((1011/1000)*(2823-20998819/100000-1336795/100000) : ℚ)/10^6 := by decide +kernel
end
end Short2755.Primary.RootGame.Alias29.Reentry
