import Mathlib.Tactic.Eval
import Alias29WaveVacancies
import Alias29WaveNumbers
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Reentry.Cover
set_option maxHeartbeats 25000000
set_option maxRecDepth 25000
def allowance (a n : ℕ) := a / 2048^n % 2048
def pass (q z a : ℕ) (n : Fin 34) :=
  let w := allowance a n.val + 1
  window q z (n.val+1) w < w
instance (q z a : ℕ) (n : Fin 34) : Decidable (pass q z a n) := by unfold pass;dsimp;infer_instance
structure Forecast (q z a : ℕ) : Prop where
  limits : valid q z
  reach : ∀ n : Fin 34, pass q z a n
variable {H : Type} [Fintype H] {p : Tapes H} {f : FrameOf} {q z a t : ℕ} {y g : ℤ}
theorem shorten (hq : Fintype.card H ≤ q) (v : Forecast q z a) (time : 1 ≤ t) (lt : t < 35)
    {xs ys : List (Mark H)} (e : Split f p t y g xs ys) : g ≤ allowance a (34-t) := by
  by_contra bad
  have k := v.reach ⟨34-t,by omega⟩
  change window q z (34-t+1) (allowance a (34-t)+1) < allowance a (34-t)+1 at k
  rw [show 34-t+1=46-(t+11) by omega] at k
  have b : allowance a (34-t) < 2048 := Nat.mod_lt _ (by decide)
  exact noRun (p:=p) (f:=f) (l:=y) (t:=t) (h:=11) (w:=allowance a (34-t)+1) hq v.limits (by omega) (by omega) (by omega) k
    (fun x h l => e.needs x h (by omega))
private def d89 (s : String) : ℕ :=
  s.foldl (fun a c => let v := c.toNat; a * 89 + (if v < 44 then v - 35 else if v < 92 then v - 37 else v - 38)) 0
private theorem mkF {q z a : ℕ} (v : valid q z) (h : ∀ n : Fin 34, pass q z a n := by decide +kernel) : Forecast q z a := ⟨v, h⟩
def gaps28 : ℕ := eval% d89 "S6'FMzy&JJ=Wb)$Bf6LWAB)~w?Mj4^@7%E19w0SYHUY>?IqJ77'S;6Uk)"
theorem forecast28 : Forecast 28 cap28 gaps28 := mkF valid28
def gaps29 : ℕ := eval% d89 "TO:mO+5/x{>;J$:2:V`PVOK'{d/waN?z^qDnGg&Vh}x/pI18`1h[EPv<&"
theorem forecast29 : Forecast 29 cap29 gaps29 := mkF valid29
def gaps30 : ℕ := eval% d89 "W&^`QDq($Gf_{YS:Li4$%7KtX'{c{Mk'gdXKk?`h%r+=*T1Vbx#Z|~%fY"
theorem forecast30 : Forecast 30 cap30 gaps30 := mkF valid30
def gaps31 : ℕ := eval% d89 "XAp*RQxFNX@?^qvYmIq<%hFU3K_KBlba@guh[mGt'lK<)A=jQ^(mx@DQ2"
theorem forecast31 : Forecast 31 cap31 gaps31 := mkF valid31
def gaps32 : ℕ := eval% d89 "Y[%RS_4M}/@}Fm0IAd:RrO8+a~>{ou502[P?MY'RN<7v[4i6zgPO^;`4c"
theorem forecast32 : Forecast 32 cap32 gaps32 := mkF valid32
def gaps33 : ℕ := eval% d89 "]4JEUwa^#6BCrcX&E=%|:6?k0)zNZ@c$gEH}anrS[vfr.6Vy7fhi&0c>8"
theorem forecast33 : Forecast 33 cap33 gaps33 := mkF valid33
def gaps34 : ℕ := eval% d89 "^M[lW'weRgC%Z^lqtVK>B|Toh1(Nn39wZi1JXuqYbM50tWVNTSw0:0Q?`"
theorem forecast34 : Forecast 34 cap34 gaps34 := mkF valid34
def gaps35 : ℕ := eval% d89 "a%#_YBItTnDH*T:Ox.rN@:M@fZF>TYOTm{52jG%<M'9703JR)q.KjN~:4"
theorem forecast35 : Forecast 35 cap35 gaps35 := mkF valid35
def gaps36 : ℕ := eval% d89 "b@7)ZN`|'DE)oON?LI]'n:P@ysX|v:Ip=>D.Cz^z?{B2C'NF'ivzys6P^"
theorem forecast36 : Forecast 36 cap36 gaps36 := mkF valid36
def gaps37 : ℕ := eval% d89 "dsYx]h31)KFL@EvxO|'9kgk&lh1lRrTB<+qfnC.U:yfa%+V{e+vul[ia4"
theorem forecast37 : Forecast 37 cap37 gaps37 := mkF valid37
def gaps38 : ℕ := eval% d89 "gKxn}4n^Ng5Fs#q@I]E0@D8DpYnIcDV~l>wf^f4SK/5y&()[0H7]b:(T^"
theorem forecast38 : Forecast 38 cap38 gaps38 := mkF valid38
def gaps39 : ℕ := eval% d89 "hf57a2vG['HPT7XF&o:#<:.`dD|gWwohwEFI=/R<O<yzxk3MkhB^Br:g3"
theorem forecast39 : Forecast 39 cap39 gaps39 := mkF valid39
def gaps40 : ℕ := eval% d89 "k>X(cJWAcOpu)krMubL.Cn:Eu~smVbQj'#4HvAKE:kuXevdW]:+>kvUK`"
theorem forecast40 : Forecast 40 cap40 gaps40 := mkF valid40
def gaps41 : ℕ := eval% d89 "lWjPdW__1aJTi':nZbJjgR(1v+C~xJtlN5HZlL:82fF%WFgP:p=08lP[3"
theorem forecast41 : Forecast 41 cap41 gaps41 := mkF valid41
def gaps42 : ℕ := eval% d89 "o13Cfq1jy]y>kt%lm'|?Em%JMV/i4)XpKiV$6zD=2/lwfJX`(I{CvwB_`"
theorem forecast42 : Forecast 42 cap42 gaps42 := mkF valid42
def gaps43 : ℕ := eval% d89 "qdQ:*=m@W':plX]oWu3vQa6Wgl.CR%sYgG21{<.tOY[3YbgU?ovMl{+%6"
theorem forecast43 : Forecast 43 cap43 gaps43 := mkF valid43
def gaps44 : ℕ := eval% d89 "r}h]j;u(d8}Nm8zNC7WZIGy3QkS0C'#D7Joess'ZY:EEdhKS0?fhql*;c"
theorem forecast44 : Forecast 44 cap44 gaps44 := mkF valid44
def gaps45 : ℕ := eval% d89 "uV1OXC1Fv]cnfZ5`=(PKHBR8nLSkj>7i6jYEhL6QzFbJ`&1p~7Gm2{m]6"
theorem forecast45 : Forecast 45 cap45 gaps45 := mkF valid45
def gaps46 : ℕ := eval% d89 "$56~g=@I6'McA{wWE6;^zpL_6IPqUtj4PX5XN>nLZ0@KPh(dK^Pg$VAc'w"
theorem forecast46 : Forecast 46 cap46 gaps46 := mkF valid46
def gaps47 : ℕ := eval% d89 "$7kLsrEZ:3DGDCj%Z097YnHGjGA[ykcuF3c}^N*~byDKeaN@wdES'7G*=<"
theorem forecast47 : Forecast 47 cap47 gaps47 := mkF valid47
def gaps48 : ℕ := eval% d89 "$;]}6L/wKzEIQx._/E@qrveRA:X%xV8q|q](0BljL/0&EGuJ:_y%=~k4RP"
theorem forecast48 : Forecast 48 cap48 gaps48 := mkF valid48
def gaps49 : ℕ := eval% d89 "$>6K#x'p]Q)H+%.jZtGo@9JK)LNl9pVa:]=}Dn^JnAcz3YyYGkziqAfAVn"
theorem forecast49 : Forecast 49 cap49 gaps49 := mkF valid49
def gaps50 : ℕ := eval% d89 "$B&{BQn2o>*J:ZMG0/8>vfB$HSzB|`$G+=F)LQvWo4m259pdSjK/G1Cv|+"
theorem forecast50 : Forecast 50 cap50 gaps50 := mkF valid50
def gaps51 : ℕ := eval% d89 "$EuU[B%`<8rcN^Zmj6]_%B2eHm?8u?2N>N'}VWkD=l_=J~XR]hMBmYHL}j"
theorem forecast51 : Forecast 51 cap51 gaps51 := mkF valid51
def gaps52 : ℕ := eval% d89 "$HMyNWQH:pkM`>*yh50]DTzRbSBL'(NYTwt{7gjTL;|QFK}~5y$/Bg8Gs]"
theorem forecast52 : Forecast 52 cap52 gaps52 := mkF valid52
def gaps53 : ℕ := eval% d89 "$L@ShGeubkVfC.Mm#>3m%+$Q`m/|CP(0:KNht:HCAT{00#;WTLK;4^D^dJ"
theorem forecast53 : Forecast 53 cap53 gaps53 := mkF valid53
def gaps54 : ℕ := eval% d89 "$P3/%K0^v+(;A/.pS|v6ZB0Wv|]o44|9]$mH1&f(DH^GeaMo72$:G?EFF>"
theorem forecast54 : Forecast 54 cap54 gaps54 := mkF valid54
def gaps55 : ℕ := eval% d89 "$T#d@NUG2]b<o)|obPG^r8?y#wKQHhL`D_e;T@t[Hcn?#9LGoE+5i<J|U~"
theorem forecast55 : Forecast 55 cap55 gaps55 := mkF valid55
def gaps56 : ℕ := eval% d89 "$Wr>Y>itVCORF.pKe[0H~7=B}81Ho}G=jAY]YD$r/9~o*Z4LC:_EnEEn:n"
theorem forecast56 : Forecast 56 cap56 gaps56 := mkF valid56
def gaps57 : ℕ := eval% d89 "$[dssB4]mt+TJ@XUd>/=9X>usN]_BUHOu/iV;pc?Lu2e8r(a<ZrX~[1NL["
theorem forecast57 : Forecast 57 cap57 gaps57 := mkF valid57
def gaps58 : ℕ := eval% d89 "$apZ[dtkO?OD5/9msgMVDG<loW<A$$;nqj.<ntGwA{y[(^iXNYg#7EV3KF"
theorem forecast58 : Forecast 58 cap58 gaps58 := mkF valid58
def gaps59 : ℕ := eval% d89 "$ec5uh?ScZ|t3/tqHK5zx]Fs)gj3pe3x9DKw)beGV0Pa2J0|'hohz?*at4"
theorem forecast59 : Forecast 59 cap59 gaps59 := mkF valid59
def gaps60 : ℕ := eval% d89 "$iTk4ke<z1Yv7CfRp~%kEJFZCVq#?]_#W[0L%AZ3sYEcy/X[F`EtK|g4/y"
theorem forecast60 : Forecast 60 cap60 gaps60 := mkF valid60
def gaps61 : ℕ := eval% d89 "$naQx3JJ[V|e|0>8Vvsj}Z7k1=6n].;MjyW`=#}sA0?mdF+afVdOsdOOti"
theorem forecast61 : Forecast 61 cap61 gaps61 := mkF valid61
def gaps62 : ℕ := eval% d89 "%xJRU(]L|=+]LkF*]<lrkQ9N>$I]rwbC)cek:GolXzw=tXk^nphrGbM%vD"
theorem forecast62 : Forecast 62 cap62 gaps62 := mkF valid62
def gaps63 : ℕ := eval% d89 "&%Lfyb5U1|Or)tg3Ih;29cGoT7HYxskR*WwZAF)`TwYw'L&}WU)5Y`l3Am"
theorem forecast63 : Forecast 63 cap63 gaps63 := mkF valid63
def gaps64 : ℕ := eval% d89 "&0K+xjiNT'3UHpF%[ehv]3Z7(103L>)3ie*/=|<QFrOuk_5Ii{zsWyt.{W"
theorem forecast64 : Forecast 64 cap64 gaps64 := mkF valid64
def gaps65 : ℕ := eval% d89 "&:c[F}oH)[GBPP^b7Jlss|[]Q+`b`L=V)[iE_)~63AY3r~8s$f^XtSs7cz"
theorem forecast65 : Forecast 65 cap65 gaps65 := mkF valid65
def gaps66 : ℕ := eval% d89 "&Ca}ErYtnF7STTgQ9Kfej'jR$</g87bCbmh+;ax_l=)XYK'i6xn2jFb'kl"
theorem forecast66 : Forecast 66 cap66 gaps66 := mkF valid66
def gaps67 : ℕ := eval% d89 "&MyPo>q6Ua}?~0X7^Qg4n||ON`)Z)}8BHV$2n[8*voKGqo~CxvXtKLm4sX"
theorem forecast67 : Forecast 67 cap67 gaps67 := mkF valid67
def gaps68 : ℕ := eval% d89 "&VwwjpMSwpZ=UAC9aQ?c?9vMkSVE]?A}DSx$P4XnF<`z16R0iy6hYO[thi"
theorem forecast68 : Forecast 68 cap68 gaps68 := mkF valid68
def gaps69 : ℕ := eval% d89 "&b5K9Ou;@:S>a#U7*7BGM^AGHCy+z+g?<7yS%yU_Fw~Tq9si51Z0}oP}P]"
theorem forecast69 : Forecast 69 cap69 gaps69 := mkF valid69
def gaps70 : ℕ := eval% d89 ")njI5r.w00t6qjP{DElhV*ViLfI~Z}VYb{8/y0/23Al~n+/2:mzOFobKev"
theorem forecast70 : Forecast 70 cap70 gaps70 := mkF valid70
def gaps71 : ℕ := eval% d89 "*&1UX/dl7PhA:JdlZa8#uj{}vntD0=V**BWV>m7HHxUe34;?jX=eizw;GO"
theorem forecast71 : Forecast 71 cap71 gaps71 := mkF valid71
def gaps72 : ℕ := eval% d89 "*:.?&ILe(gmXm6a9mqf@K)Bbr;jhrk(ap~_E;Oz~~?_'^Mu6NXajDD7{rv"
theorem forecast72 : Forecast 72 cap72 gaps72 := mkF valid72
def gaps73 : ℕ := eval% d89 "3EyHLCz8U[#s(/)u%x@WX4i]3cy]7}PgP<#[<:+RPnkQTh2$YiWE`g&`lf"
theorem forecast73 : Forecast 73 cap73 gaps73 := mkF valid73
end Short2755.Primary.RootGame.Alias29.Contacts.Wave
