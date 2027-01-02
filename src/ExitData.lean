import Mathlib.Tactic.Eval
import Weighted
import Active
namespace Short2755.Primary.Exit
open Windows Pooled Credit
set_option exponentiation.threshold 100000
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000

-- All charges in 2^-184 units. Block counts are external inputs.
private def b90 (s : String) : ℕ :=
  s.toList.foldl (fun acc ch =>
    let v := ch.toNat
    let d := if v < 45 then v - 35 else if v < 92 then v - 36 else v - 37
    acc * 90 + d) 0
private def dec5 (s : String) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (s.splitOn "!").map fun r =>
    match r.splitOn " " with
    | [a, b, c, d, e] => (b90 a, b90 b, b90 c, b90 d, b90 e)
    | _ => (0, 0, 0, 0, 0)
private def decP (s : String) : List (ℕ × ℕ) :=
  (s.splitOn "!").map fun r =>
    match r.splitOn " " with
    | [a, b] => (b90 a, b90 b)
    | _ => (0, 0)
def lastRows : List (ℕ × ℕ × ℕ × ℕ × ℕ) := eval% dec5 ". %Rey?X7F'ldGN5 +Ld5*zH|L?xgJ? %dLkKA[zgO0q_$J $#jUjG'meKMO3!/ &qE7?}Yv0[TtbI 2:r|et+)|;vv/% '7$UvKq3hn7_W4( $cIjcmaw7_XH(!0 (iL:~S.MK`?c,) ;K*X(bmRvBUsHz )KTD&W~uuTgq1i? %iexdhFv*McbJ!1 +NEVp*(&{P0RG7 Ib;'d?#S@Gf6QL ,c$tH,.|VMyjO?x 'H$jk7z^[vN^t!2 0;fAA}eRN2]mt+ `HyR}bojWM|oX, 2E=0,#w?t}/?JX? )r5yqs%BDo6W1!3 5Qz&{R%mN2yZ94 $%''M=E.r/9u&F0 9&'6[)PTfupmal~ .OyI0Dypdw,@`!4 <cJq;@VmS>s7jr $VEc9lR6HZ2Vf_I BI|_)?{c%AuZar` 3j].dc?O,yzj)!5 FK1=$mFb/7`jOg %C&LxVz#dJ3zJ)J ORdh?pkZXwOMj|G ;E.]CSMNp6(F|!6 SSml,Nq>[D6}CX &O2.V:q?f+Va]^' b]AF|+WuLeKD/w0 F1Wt[4V%:(q@Y!7 e~lS1G('2}gdS8 (,1IbJ;B88cqL=B {LJ{h6w6/e4K.*J U>XNvN+ZX'YKD!8 }.w{0c;U(`p9/^ *GlLC_87}+@Sutn $B7@%k7F@fgWgH4( kCxQQ`c/oM$v8!9 $@S9tN|[ou*cMvX .[Y<DcD?er}sB&4 $pmY<1ef]yjQ*R[f $,EH?(j~NoUf1@!: $i:)mzaEQN}YD9X 3+Qd<`s$ha9O52i %Ry}h5Q[|:_IMYCu $U$+Ke>U6o2#`d!; %AoOE@n<:;.j7Xu 9<4f?[Gpm/@^b/5 &JGiAt=*j4=*595T %0geCmC,3gy*rp!< &)KOQV*kL$vELYL Aeht148VmqXE}y^ ']:f[h4,$:g=[0<O %z%c%lIvC2@Is*!= '%#@b]j$|i2:{.l M6D:j_=Z)<Z&%P] )69gCRCD[nZ)+C?i '$[iQnQHn+^+>]!> (9E,izObCvXA;C( ]dYBjPQ'}3?:.G' +<0e0h1/eFKzdme6 (Kq/:,2X=(vvPG!? )kPDxJD8NzX}K#u rQ&:dYaF'2FIima .{;_sf;|$(OEX]tt *A&7|GTv06t)eL"
def splitWeights (w : Row) : List (ℕ × ℕ) :=
  match w.cap with
  | 1024 => eval% decP "$6V`V0 !%7S~/x !&XR3z@ !(2:8&N !)bDYU> !*r/MLL $XLV8<!+LJG1c %%VO5d!+D_(y] %GQ})r!*`MWyq %[]N?H!)SH3DQ %`hl#P!(5LnoZ %S~n(m!&smnK[ %;Hky1!%euLNZ $uoE;i!$m<u?@ $QMQn+!$/jhan $/dc#O!aW/<G mOwl'!F=M)) U1m5G!6P[*G Ck(U~"
  | 611382492 => eval% decP "$6X0k6 !%7acnx !&Xws2A !(3+?): !)cl>?o !*t6;ml $Xe>6d!+O*KgL %&#'F~!+GcN.R %H1Q$L!*c^Xo^ %]M4u+!)VKEde %afq}q!(8/hOd %U($Rn!&v#1YC %<Mzd&!%gWAV1 $vmtQb!$nO':D $R@ROG!$0Xe?? $0H]dn!b*Z1v n%Jm^!FYPGi UU3jv!6aaOn D'T)<"
  | 2056437386 => eval% decP "$6[RzF !%8#SFT !&YtC6E !(5*~tl !)g3iM' !*y.l=] $YBA1|!+UFJ9' %'&]L4!+Ny&9X %I`fQy!*k5M(m %_JDfC!)^`Ou` %d'xbF!(>Q_xG %WW>2T!&{8b~f %>}EOd!%kWLmK $y1d1(!$qCLja $TD.]n!$2S6rC $2)q9#!c@rZ> o@A??!GBav3 VOi|Z!7,5F7 Dd.BS"
  | 5333738689 => eval% decP "$6cW+. !%8h+Gz !&]'4h/ !(9Zu?u !)nrcgd !+(AXV{ $Zh(w2!+dkSK8 %)H/'E!+`SFII %M.)hi!*|UVE{ %cx3%i!)o>phc %iEu~%!(M8[VS %^B~8a!'+ATs5 %DjcU)!%tqf3~ $~V<W7!$x%2j: $Y)sp1!$7&jU[ $5z49<!f6ann r?c#U!I*w4C Xao*g!8,UH: F7u(;"
  | 12148001999 => eval% decP "$6oO<o !%:8`X) !&aOL9c !(B|hIz !)~w?*K !+@t_3Z $^_}qC!,'8^xd %/@|LH!,'m/Ra %TCDnd!+F_89O %mI{T8!*8&dDp %tb0fx!(n$UOH %jal6t!'FXFC= %Q6qc@!&.+6jM %/87L9!%*_Sr{ $d@)bJ!$@~#i8 $>FH&6!lYSR* xrbM`!L|N`+ ^PU_l!:CFGZ IXG^K"
  | 23265933138 => eval% decP "$6{(') !%<PIE{ !&hS7o9 !(R0=(p !*><9=o !+i$p{D $cC/;Q!,[CE&] %7E]f7!,e[TK& %aBL{'!,+1A&+ %}AzS+!*vkypG &+mjj#!)JJB{M &#hG2E!'uhFGz %g`J2B!&Q~7I7 %CS|lx!%EngCu $v>,xT!$RyOEU $MAf?*!x7dwy $(X=SZ!T,'+t g4UJK!>Pzcm OcPbI"
  | 39128479546 => eval% decP "$6z~N= !%?F=}M !&r/F1` !(hM@n; !*e0}p) !,G<g2/ $iuESZ!.MB2)~ %Bt3e`!.er@`u %rl~}^!.3@CL8 &9uS<Z!+|W_@@ &IWjwr!*GT?W2 &DvAgd!(e>+$m &,qj@d!'1x<Zu %dG'cE!%qY[,f %7sBZG!$q`'tZ $fHgF%!$0dq`L $<d8WU!a6J%, uU4k>!E^=U' YxQZ0"
  | 55336026449 => eval% decP "$6g?q{ !%AvvWw !&{DP`_ !(}klm4 !+1&it# !.(C:9e $pEkUk!/DXdLr %NZ^[<!/n(CTM &)#xiJ!/DoOpH &R{VP7!.3<uBD &igsC(!+Q%~r& &iC4BO!)`Y.Mt &S'BI>!'w1PII &,`bw=!&IfrB$ %XxLuO!%:e6x+ %&c&LK!$HdsY} $SQSSl!pAd%@ $*y'o/!NbhI8 gQ7}b"
  | 71761947897 => eval% decP "$6>lI0 !%D&5D7 !'(+&bT !)7p)MP !+XR&>1 !.h`q'v $vccT^!0@Re^G %ZH>$t!0}ka'h &<j@BA!0aU:(R &n@jZO!/Q0,gq '0/klQ!,hS(9x '4}G6`!*hT4kp &}<rtI!(lcDgh &VS9O/!'+;276 &#i3=r!%g&(|# %HVEKN!$f|l'q $oIYLg!$''>$2 $@i~2i!Z'UM: vl_0Y"
  | _ => []
end Short2755.Primary.Exit
