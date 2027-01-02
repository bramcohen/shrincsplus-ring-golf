import Mathlib.Tactic.Eval
import Close
namespace Short2755.Primary
open Credit Windows Coverage
set_option exponentiation.threshold 100000
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
private def b90 (s : String) : ℕ :=
  s.toList.foldl (fun acc ch =>
    let v := ch.toNat
    let d := if v < 45 then v - 35 else if v < 92 then v - 36 else v - 37
    acc * 90 + d) 0
private def dec3 (s : String) : List (ℕ × ℕ × ℕ) :=
  (s.splitOn "!").map fun r =>
    match r.splitOn " " with
    | [a, b, c] => (b90 a, b90 b, b90 c)
    | _ => (0, 0, 0)
private def decP (s : String) : List (ℕ × ℕ) :=
  (s.splitOn "!").map fun r =>
    match r.splitOn " " with
    | [a, b] => (b90 a, b90 b)
    | _ => (0, 0)
def direct : List (ℕ × ℕ × ℕ) := eval% dec3 "4WJ}1Fp0;890gXW %ptvu0^qSlC4t=4Q .|'}:W!=?gM3h,m`JO.+OL 'k<]mJvjkRXFJz0< ,{P>tD!IfScW+d~hUp?j_f *n4zg.=;tJ@0`Lq$ ,*h|VG![+3SPNq1lcQ)0,' 0M?:WKdmEux1_L/6 +@p27a!t#zvCkr*dW6=v1Q 7K~2KD_>/3FA@YU. *_1#/l!$9TY>YsvBxCCd@mO Aje<rn}:uW7r+o6V *'I/y,!$f<87{(1.xY7<ChW Po<t1fJLGf3%S)HR )RZv^g!%EL1Zx*&#A6RS1Rc gMHulo7@^k#V7di1 )&uQKB!&8.Z%YejU3jsa.cI $*4<KX=Y.~oC<'?^k ([W?TV!'B>rUiwVbiam5o*1 $V@T)eGD{3@(^~LcK (9(35}!(k328}5,i)eSi9lz %8;vp,ZDId8e)6WG( 'tsD$e!*^?bpYY4tTR83AJs &0l,$3C3QUkxBiKYd 'WYxu@!.#|@qVdY=%GMADr< 'GGFVh&P8dlw[Yrkz '=uRX'!1%HRVTE<BVN{rc.t )*k:bK.b1YS%Pt%+E '%M?'C!4p9)of3Me,v6>aun +DJmJ2Gk6ggK?K{;Z &l&:y5!9[tKCGSf::Aowd>[ /G>wOtsGBk>|BdNY@ &WHQvi!?Z+BYB'Nip)o)a*< 3HaU3XUsSH)JKbd`X &EEps*!G&QfkY+zW9l8MOsM 8c7~Z|T0g,[W|zbE| &4k;]c"

theorem rounded : ∀ x ∈ direct, 0 < x.2.1 ∧
    x.1*10^12 ≤ x.2.2*x.2.1 ∧ 1544*x.1 ≤ 100*x.2.1 := by
  simp only [direct,List.mem_cons,List.not_mem_nil,or_false]
  intro x h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def weights (w : Row) : List (ℕ × ℕ) :=
  match w.cap with
  | 1024 => eval% decP "$6V`V0 $)rbJ!%7S~/x %8?d<!&XR3z@ '&C,(!(2:8&N )QO*/!)bDYU> ,Hmg}!,KX$ae 1fmkS!.N}sCG 4gWfY!.i2'$O 6m5gc!.=+':: 7WuiL!,51{D~ 6~pX}!*fL]uH 5<;^*!)07ZEi 2jD8L!'[engD /y71w!&?gH.H ,13xT!%;OKb> )a9O,!$O('(K '^gv#!xK;;M &+:D.!V<a^F $|m+9"
  | 611382492 => eval% decP "$6X0k6 $)t#>!%7acnx %8LMH!&Xws2A '&mKC!(3+?): )RU%2!)cl>?o ,Jn|:!,MwV$P 1j>su!.R*P/K 4l^YQ!.lp|/{ 6sl?^!.A+jef 7`d5x!,938cV 7+@eH!*j4j#R 5DkuU!)3N,>F 2rB~&!'_F7(o 0$83m!&AlVfh ,6|ga!%<~C$. )ejfQ!$P.%{T 'b.<8!y0a3` &.^6o!Vf6V* $~IU."
  | 2056437386 => eval% decP "$6[RzF $)w$b!%8#SFT %8kHF!&YtC6E ''trk!(5*~tl )U(_>!)g3iM' ,OXdX!,SM.KY 1rVjj!.YJ'b8 4x_UY!.uYihR 7'LB'!.J[nl1 7s:I_!,BeIX& 7@O|u!*s)z*x 5Y*jV!);7(OJ 3)F$z!'ef1zP 05zPr!&FdWHO ,Dnba!%@Z(+C )p[GX!$R^4vY 'j3y(!zoKsj &4CY]!Wm?eg %&>+("
  | 5333738689 => eval% decP "$6cW+. $)}?O!%8h+Gz %9S8`!&]'4h/ '*AEM!(9Zu?u )Zil^!)nrcgd ,ZI(0!,a)_O. 2)GcQ!.k4_OY 59+2R!/.^M33 7L?^9!.aNfHe 8Bot:!,Xagge 7ovGS!++WZl5 6,vDz!)M,9I; 3VEc@!'tH~h6 0]cRM!&R,&ZG ,ezz[!%H}zkt *.o{f!$XRDoD '||I|!~ig<* &Ad'/!ZAKMQ %0CoV"
  | 12148001999 => eval% decP "$6oO<o $*+y.!%:8`X) %;$@Q!&aOL9c '0A4G!(B|hIz )gWhl!)~w?*K ,r$<r!,{T^$z 2QxiQ!/3U[F, 5t%qN!/Y1PBE 8>K7h!/5)4jd 9Cd/.!.,eq+i 8yKuS!+XcBc= 78kp[!)tl9&Y 4[[}m!(9@J7c 1V{6u!&k{ZUF .Q2Sn!%[EHlJ *g37=!$fM6|g (KGN'!$+N%?t &`:X&!`xk&& %DQDi"
  | 23265933138 => eval% decP "$6{(') $*7;[!%<PIE{ %==rP!&hS7o9 '8;5Y!(R0=(p )zcZ|!*><9=o .</@Z!.LD|7r 39OJE!/oe~ip 6{,],!0Fz~G* 9f7B3!0)O<V4 ;)n|F!/#YeZG :pr,,!,K3g.o 93~WM!*^HmV= 6NIUO!(rS570 37eZ,!'=,q=J /u+^I!%}<6a] +pIT^!$}l~LT )<;zk!$<=YS@ ';)lO!k5LF7 %jOzU"
  | 39128479546 => eval% decP "$6z~N= $*76_!%?F=}M %@4gu!&r/F1` 'C)ie!(hM@n; *:XkV!*e0}p) .rMCV!/23,bf 4?,<Q!0m7Al_ 8Uz%E!1X`@_S ;sm=;!1I6seo =d7,m!0G1J93 =kRdI!.iK^?r <7|6G!+o0rBQ 9HO*Z!)r@A?; 5s+EJ!()Mze. 20bg*!&X(l;] ._:Mt!%II*8~ *_T,j!$VhZmG (;KW)!|Vl14 &N>/C"
  | 55336026449 => eval% decP "$6g?q{ $*$^{!%AvvWw %Bf:#!&{DP`_ 'MO,Q!(}klm4 *UOQ]!+1&it# /N8|R!/uf%lP 5I*aS!1p5C)/ :;3]>!2t)=>t >6X_5!2tl'A[ @YStn!1y$ibI A)PRT!0;F45R ?azY0!.4^Lt3 <kX8:!+$n4Ac 8{S>=!)#`@8P 4m]KA!'>H:ES 0nh{r!%y7H/j ,AiY+!$x;hqK )PtS[!$74|Gv 'Bj^y"
  | 71761947897 => eval% decP "$6>lI0 $)]Fl!%D&5D7 %Dr<[!'(+&bT 'W@,T!)7p)MP *q%L%!+XR&>1 0*n,C!0`DTYT 6VL+5!2wx#`< <']^3!4;U}G) @dQ>i!4Os$`~ Ch7p1!3^;uTC De+^L!1yQLLX CVE%^!/fn'a: @^=[g!,D7Z7s <TRVr!*,$AQ( 7y#U9!(0YKHN 3H5C;!&VGFQX /D#]z!%Dn=3w +#~QB!$Qq5Yp (Ivn_"
  | _ => []
end Short2755.Primary
