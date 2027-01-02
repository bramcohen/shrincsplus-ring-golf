import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q12
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
section
section
def s : Setup := ⟨32,12,1,1311519765398628909436819,Cube32B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~~"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List ")|?1s&_.8ZaiZ+Dt)elhsoaBYPYh3~%*uaG|;>YN(gOMUFo3JJ.lzE;aiW(~)AF=z3kTywL/sq#UiH^ZTL]leCFE~)O*1Xp@dO+$h<rM/K|Y(]pcwIm9~&MH`PwXNkTVgC3DN1*(*5DP@R=~$2z%^#RJ*X(.;$Knwb^6ZL:T.~;|'Z|%spEaw`'a5sz;N=px/~&vPn%et48^YZo9eL21<Py=~LTbK'MkZ'v]`@C7kj?SL~&?#I0>cIJ}9]v*n4;Bk~3}aht^^FuT4`bIeK(~RX3^A2F@}A&]N@;~bnkuU6}EDjNk["
private def l0 : List Nat := eval% b90List "~~~~~~~~~~~~"
private def z1 : List Nat := eval% b90List "0x,<A$5_+f3lEH{N){3~8>=69r341WReSeB/t,7~26`3MOVBS#$SUTTaCfq~(p_y4^d2hSJ9'HJIQ$V~$Vkgn>tUTYnQjVS?BHv~=[yu.]ivYrEm3?|;MN~&:Wv_O_=Hd#Uzg8<M`~=+]z)f?n3K^`[2m47~$H6%W'#a<dPN[pm#{~&|bf`VWI/L,mgP)h~'V)+Tyl>0LY3[b^~*b,(c*f2o/AIz~(lHR.[m&a(v"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "$MEC+zE5X^UcU)atd<=(x<Ga0kSi~67Cr2)E&|7pV_EeO:'@0;[KZ8yC~K3{?x7Nk#/eWSIzNZVfD*XH+Qv~3{o3wVLOeGGQxG%Ba+P5.h2H[~&+wCIT3gt0{:^vTC21A9rC=x~CrF%9QwGQOyN``s/O9V04>~%H4wfIbOxw$HP*tw@51gr~/&;'Nypzg;ox14wLF&J~F|=Y9U5D>yu@eo#@&~oV0Vr$'M>yy[05+~~~"
private def l1 : List Nat := eval% b90List "~~~~'E*VPM0cL5mIj~%_+L%.yKB}2sL~)`phM:Qq[izDi~/YqGJQvL?m4br~:cDyh@d8*=%0Q~&AN6Q4M'T_0J.~~~"
private def z2 : List Nat := eval% b90List "%9A/Q7JC.[4Y'yk*HtG~$Yb&cq)8H,Wgs8:oaHY~R$$WW>3`@eN3p|2TrE~0R/nD3WNKsKIo:}9K_~%Jx<d'@1;_ZPME8%pv~A6zVsS[cT}@VvQ`.S~%fgiMkHYE^AVPQpUn~3iFROw1l}|]LCw6E~`qM;?S1`/DLx/+P~$OT06E>=5eg;7mL~$EV_$mKu7e*i6H~%Z3)fm'0u_?q~%6gMuz>4@9"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "/&=xzidA1RONfF5_yL9E_9?Nql~$;Ga|g{'h4MFTOHe8mo}Wws7:b~&3jN`^Od.<cJvo:iA5j5YMGC7~$M/aJYqmKS$6}Kx@.vh7sgR{~@D+KBk#ik<3outG.^/M5rc~&`ee_o|<>H)U=X<3Gb?G}~?Zr|S[=c[:Hw=?L=.|I~$X[<>|xfT>>|'3M0)3~(]N@s_W2SklhRXjG~1@sL:CX'aRE5c6~~~"
private def l2 : List Nat := eval% b90List "LT9?&U><;$QcL~Rc,odfS6>h4)+~Z&c#^;Wy6H`/A~jp'.wO1Mp{+AC~$_VChH{o=;1#m^~$xwsTd]dz1B'][~s.MUq:K@WQrX>~d$jAc?Vm</@]k~4I*xu+xxM]3e}~$BO'EcW>U9RQ:~~~"
private def z3 : List Nat := eval% b90List "'G:W6MYei{=$Y4Q?G9~$pX'P,]+gh6GwQ{9U&~2_vG&(]gMaP?eONdt~$CL)dMVFl]h5)/7Q<~6?Kv{qh>QI^*};e8~%GcSTc;0]{2Ot6[5~7{d4i^:?1o6tq*2~$>O?hWK+P]&F)8*~()HA7{b?c_i4a/~00Oq$7UMrB|vM~,|.)VHSkT{&U~7'$++VOy7T~4:yIXw;["
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "k%g1Tst1p,At@L8lZ0$S%pan~+XxleVO(G[%}DI0'_oQR.m2<~:GwoX$tj'X%D<b_S'WDREhz~.eo^Ug]kQxR'18,,Rsv`Ia~%I}q@X;i}@<`q/WWc:m03~@zJh7kl[z#TXT%86.xp~%S<*0<wMXW]Mv#weDZ~1Goek`7zQ#.rfAF6~The3{1Za;$srtp~~~~"
private def l3 : List Nat := eval% b90List "&+%^fbMr;LakhL~&.K2obU+K$6B^=~%uH.w+aMf,J)Sl~&5zGr`aIT,v,?B~$s4kz]WU$UB`'p~$bB,)jw*NP`Y4w~{?pJ6E6n%WeDx~?2/Y@S$|vubFC~&65^V[8d8{(]j~*Z>KXjL_n0`~~~"
private def z4 : List Nat := eval% b90List "$teUd`/&I6M6;o9S|~N?5|SN8N+9M*AOpo~%F7*Kq<V8Kw$Owrg~/$2z=%?OD8FwW/H~$OnqEUD&uDHztg;~6gzO2AvB:&:&+a~%V.lZb%=8h<<c>~H@3.C=`vU]LTi~&XtFfcPBn@&JP~y7jQTu{s.g[~kk4+?6El@b~$RHj_AH&=~$>q+C_("
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "(D%Lo1N,h{w^9Hu8np3MZnC~_k{;Z6TgNYcSfDNyNn4rPU~$e>YKj&E?9/jzjqB[.gPhS~le(aLX|6$uwhJlWHQU@<~3lS2vMj}(wZjMwU7LBW~%(PS@]:u6mYY5Y=}nO~3Y=)xnQz2#Odc}lm~u$6*/J>X=Ae4]V~~~~~"
private def l4 : List Nat := eval% b90List "&CW4Pc6jgWW9@O~&=`t42Ax$2@Z'B~%`MB$kXqYJ_<''~%?wxM9pmR#uz(s~$`gPuubgtoChU_~$1,LC;=piT#eC>~E*^4^_%<y2Fes~)?2|ChM?H7sN'~:M;oDkhhQ4N~YQr*pfss(~~~"
private def z5 : List Nat := eval% b90List "H$Q$7li5;Igfj7'~*B^62CQLURvh/Ul~Da)Z$V>y}SgD}/~&?[xzom6S>l<8R~$job(riy_/'TDn~$2H=]f|y)jwT*.~E6L8;M3,cjMvb~)?r.Hrm<oAgd3~=,g2wvWvz2G~)Kdcmk_yw#~(Gm.x9m:H~.@k*sxZ~+n95*"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "Hb`ryC=A9SPMv#J1([z=V~'S'aFBNI3wG>2MF|MfFKC~/mf=Mz|'xJ^%ZIn`PJ+7~(TlKANd2'D(f?xtSug#~$87tJLx;>U30P1Nc+B~2>z}h5C2(rB$tW'J~$78nPAzR<T_Zbb/~~~~~~"
private def l5 : List Nat := eval% b90List "%p)FA(qjY%0<nM~%x#R_([J>U?qi]~%_?l8QN@,m/MBm~$}nu5ZMi2C5V=u~$=HmW@H=W2S)yf~D3rQ}W'w;eLj'~+FJIpWZ7Xd,6l~OCH9CQcIc|m~$fQdkbkwkm~'08UvY6/~~~"
def wild6 : List Nat := eval% b90List ",Nk>rP9|<)Uw{M~'Q^?;c3O($7lwT~%i5G&ne55X@Im@~%#?O)Y*tK}?|qs~$=Jw916S@;}ISK~D4#:wqb&zOa?r~+FK>ad/*1rUT&~OH8Y?hdc5EB~$xboulAb$B~P<rPJ&}L~I+q3'ye~ku]zL~aZ?"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream32Q12
