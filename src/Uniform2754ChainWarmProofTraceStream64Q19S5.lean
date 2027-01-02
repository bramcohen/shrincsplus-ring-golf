import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
section
section
def s : Setup := ⟨64,19,1719,519285224570545157224967746,Cube64B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "&VVR4ulrega#>Q~(<ndZRPSl:=oV3~&.+x)1?+xC#h)K~$/b)uw>E2;BdKS~=PL=$]=BJi{`B~;G<xYr5X//HfH_~&0<rpi%p*uueCC~AE(7{`xoVc^el~(R7ZYd;ee0J{3<~A0ev);<vEp7:>~$RtOD=5Fd^Ou<u~%L?{aGl|ao{TC3~+Tp7v$fE/[/5|O~HMSY+dPww1s8~$FF4X^bsYV$~&]m33bzXl~*0z8E=j~,t(dy~+Y`~'"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "(46#1|4MU|%Xoo/oS9ZKK:l9tC(lO~$H=FO@YuudWAO]Pa2FnPmq1Cj|f#?~&vqI0{2y#@vJ55AoumyIjt)uersA~&Q|5vobM2C#g]a9(uY.[@2onV*}~$b9rc29N6Q#nWxUX`?7E?N]&7[~Sb%V5,8I^S@'}?y]DAkX?qI9~/$j`#b+3K+cb28&ATz2+e}v~$y^#N`8o.Kl9l?DpgR:54q~<9mML+NL7^WS7g,)57iT~%d_U0/){7XajMdhXCmN~9uBeoEU(Ar4}R((^z~$ZGT2g9bpPW1%*vs~~~~~~~~"
private def l0 : List Nat := eval% b90List "GQU/Y6?5x##qTR~;`rVhU(>g'Mk7p~L7<UOJq>a><:b@~$QV<ES6aKQaLKL[~1mmM}A;(HqpA6X~Rr#LA>})t^8RO.~.'^%NikjA//Upr~MN$p8jIY4?JZz_~AH*+,f(I3?a&m]~UT:{3l;<]OIgE~~~~~~~~~~"
private def z1 : List Nat := eval% b90List "&*B>b$?HM$zN$DERTuxJ5~';`D;:K_$Ze78G&@JXC[%~%[gAN%l^M.rpvuh5qo7Ud~yA7HQYCp2z#7Pj3$*uYi~7iysB>AQ}_&Fp_%kKe1l~&2?PUYhxH=AD}gME:}Pj~C6i)FXDoR@3=Fm&po<5~%FDX>a|{WHnHF$x^UjZ~.c@6|8Fal%Hy6Ir#X{~@+aZa}50Vm*y2CPOp~C^9{xz%1|An8cd||~%hS._VqP&eXj7t@~5+$ECm+5b_w{/~y&CMLM9/h/U~&^#WqL>Vhl~.ixn|(in~;^+X5j~H9Qu~Fa~%"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "$&nSyzpIpE,FrB#I]h<9cVD?'133~267B6#q%3]?Rqz*YY,2*KcZr27W~GUVy'juGVn$Rao&fJ`1#L(z$Mj~;1AvL*D}^WA_O{AL(@PI/8`OT~*ltOMO9YW0[U;V=8(<,YOmx2~$aL2[>6CI<%&mM3L97A4;o^~:YyDvGodE>h041;d(hE,u~%T/s*N:PX70nE&O[uD.#~7PeZh@,Z%;%1:gi7hS~$:b<Ow/]'#]a)W{4)~~~~~~~~~~"
private def l1 : List Nat := eval% b90List "3fy`1k=>k==PHh7~5OItdYsM0'210c<~2<z4sP96sm#2dB+~/{|S^6D%gA}m*tN~0NgfpM2V#c*xCh8~*E)&U098;R${,Ox~'k$wR^Mq#h=<?Jp~&M)&qW,?a9/akuM~$X=On)eN{QTb(5p~IqPY?|T*;ebR/f~~~~~~~~~~"
private def z2 : List Nat := eval% b90List "?I.74DoCP3w$2CJt/Odx~3'VK^%vOmS4A0l>@N2QV~%jbk(t3q9fI=@o^6Ea_C~X6jYaO,vde8uaqrM'&*~,j$q$o>>Hl,wm3Pd]@4~$?uqA>qZq36A(hoIU3Q~.|3@iU|<,'0H1.]&CK~dEE%H?o>Dnuu/FZ^N~%djV7Yv?uBp$^ym%8~)+;i5,i5z%zm7kD5~(r`z+??+V]QfpEH~SmbiZR*:U(7.=~&OawDe0KN_0+~5}gjmbS@Al~mee+&zDK~%STjXB%~(nN,s~,CS~/~%"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List ",Ih^i|ZJoeM<6N(q*v5R1g$FoU~$>GvRVZX{_v6Xq{<8ne9Amv#N7~&f|(J^H{Bz53r[r;p*)6(bgOx~%_v`1*sQ82M;;M42n}6sWsoC~{;xY2v{'&|%7=|>w%bEBUu~7vNu`(2,Z?[^iOAC.UXuW~&7jg41z;z%gu}&%&{8|,~FGF$<kj+'Kx@/7CxBU~&2.Q2cOsQ`5MRV#T`~6^j9H=T0&pUaz;4~~~~~~~~~~"
private def l2 : List Nat := eval% b90List "<OUMYd1#z8R(ql:~<a9d?5m54%,G4F#~8GqCeix88sc#Ehz~8jZ?T?T_$AL=Vik~2.)?ha/+t]8bCg7~146Cb>7`olvyCG<~)EwePT'{.pP^#>V~'=At:=:*MmrtMiI~$QKlc070@W`@ox{~%E?$<|x2R5BcEy~~~~~~~~~~"
private def z3 : List Nat := eval% b90List "@F:a?FA=m4H{6c<Xr.;~.N1xI5/OR`@O0%[o]p7~tako{JwGi+6f{izigf~*&f[g={f*UnnGu5'Z]~$'*SrFF>pk4D}V>'97~03{O4Qq{O7<Rlv>;B~$0Sgb|:BDE{Lhi;i@~)[NZH%+>/A|X|9mo~>W65jXhVYvpe%+l~_P%dC+?'Alk?QI~Z0d9@*AN>w3ZF~'|CoH1p2esJ<~DTL[e]cKdf~$t`[kS#j7~*c)Y:.#~;},&Q~[HU~$%~%~%"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "sgsl9V)=Oppq#3j]l`<}[dGO~/L$Ax645Jx#uFd}I9&l0M,1n~Ey'TSLp3E&A;+Y_Uv]m(2QU~<x<ZYx%)>@*zWlq8b`VoY`~,DHLBTyLvw%{GM[@/dBnQ~%83z#8q2|U(aPp1ObhWO~D}O2x:EZ(/NK[=&l5J~')&ZJ2oAqPEG<28+P~D^5+4+#qFr;`}4(~~~~~~~~~~~"
private def l3 : List Nat := eval% b90List "=%W/;NPKo&`t`KC~;RvjELDIi0|AV6@~:nAA}aMkEG?35RO~90,]RH<e7r%V)bY~0]X_(fM]E`6pU<X~.#d6>ocSD6,r&Y<~(rxXc)Uo{eg6X(d~$Uq'BfrzEEKW<L2~&9_/94;q.Vjx<V~7tCEI[p0f}@c~~~~~~~~~~"
private def z4 : List Nat := eval% b90List "/mL1/CfhHm$=[?SN0y~&.eKmN+@^uDS<8@zvU~4^wy?V=<QX?ijH>)`~qpCC?3ttM@eG8H<G~,i?{@#?Q(vbwmp<3~$Cieg:eDB{xp*q+&~495B&q&T{]qO};;~%8Zf,_$tes_n,*U~(lKXh[`G.9xE'C~(yr45;V4u0y]M~(S*lb?o6)d_O~QC7]vYJ2K(~&AhGT=:Y9~5?M`N;z~kHXn?~%MjV~(f~%~%~%"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "*nLXd_Vg+M<M6lY1K:_T3KO~$0`urxrl:FxTc1)}Y^AJ&*W~&Ff8XAW^Xu7Jc57WiqTa0U~%N5N,U9BZ)bczuwG2duoR~w%hDWK.T%W*(5TO_gW4~7B571})s:*xnj')J;@~&4y%GtX?>y4]Wn9+l~E0b'+_5n8+T7k:7~~~~~~~~~~~~"
private def l4 : List Nat := eval% b90List ":Jf4FKT2+F]59Sk~=PC{:Ts;nBed]Yk~9.7Bo)Oa_kF{lrw~1DhIx>aO]QD.a&z~.P)#(Y/ikF*2$$i~(u2WYZ9AuEGJEZ:~$pjkI,+b0A`k{s/~&T3N]@Orcq4v=O~AUtxRml1PI_E~%&tbtSW`)Xc~~~~~~~~~~"
private def z5 : List Nat := eval% b90List "&'l9a.2p=D^H`@p^5~cLat)*L`}S)<Uj>5~&I3FI8r*je9fYf?w~;0G7ZMAG(lNWnM%~/N9/J7XnS@aQJTg~)%76|8)7*RfQSuh~$qmcCN6M1JNj^iH~&Z/OFz)>[*_;f+~X;>seHDb{{@@~XrYl<T:FpQ'~U'Dz'q%S/V~'R7P8CDv8~AVA)>dK~$eJovk~*$$W~9u~%~%~%~%"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "jU}1c&iY0ogmWkFnG,lSR~.3;Zw].fUVL7nkNjH`&}S~B7jNZYyitgJZ>Z_(Z^Sk~:/yWMBzjr3Lm7/7w#8=~+<av+3@ObI@v.09Vpu~$z<^)z|f1Qh[2*+Ak~?%5`ppZ,{o|3dI/~~~~~~~~~~~~~"
private def l5 : List Nat := eval% b90List "6EQ&J6K{0Y#J(DR~38J[8.8fL`xoYec~50o5g;1bo+ap,rR~,?IOIP'|I<fgl%+~)kW@w;trx^(;<g,~${B>ISOz1RS5gbD~%twbF`LJ+n,0wS~C^[=;/(v1[o/~%{>i?XC?E*w~6<|f=$.2>~~~~~~~~~~"
def wild6 : List Nat := eval% b90List "v34p(g1viOP:1Za~BclTyzs%h6Q?RQL~6/7.'d4v6g@_[*W~,C#).T9Ce'#R:3V~)khkeW+$eBJo^^4~${CWA]5CmoHDsjN~%u&,z=d(GDrZ1+~D9tz]vrTkjgw~(9sB0`2u(u*~(>cz|nB6.F~'vSTtK{Jb~L@NkyY;~%zmU;U~3FB.~cY~'~%~%~%~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream64Q19
