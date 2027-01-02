import Mathlib.Tactic.Eval
import Uniform2754PairedHighTailCap
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Mass
open FastRows
private def decZ6 (s : String) : Nat :=
  (s.toList.foldl (fun (p : Nat × Nat) ch =>
    let v := ch.toNat
    let d := if v < 44 then v - 35 else if v < 92 then v - 37 else v - 38
    if d < 64 then (p.1 + (d <<< p.2), p.2 + 6)
    else (p.1, p.2 + 6 * (d - 62))) (0, 0)).1
set_option maxHeartbeats 420000000
set_option maxRecDepth 83000
def term (t d : Nat) (i : Bool) (e : Nat) :=
  2 * (Bare.claim t d e false 1 i 0 +
       Bare.claim t d e false 1 i 1 + Bare.claim t d e false 1 i 2)
def base (t d : Nat) (i : Bool) := acc (term t d i) (d+1)
def packed (t : Nat) (i : Bool) : Nat :=
  match t,i with
  | 0,false => eval% decZ6 "rS0&b%~~pE12_GK~~qE'<PQ*~~q<8'&E$~~p+X8^87~~p1;%RZ?&~~p]9S$)M~~p?H&^`2*~~o5O'AXX6$~~n=Ca3CA63~~o'4=2_.B%~~nM9I3;1Q?~~oH#Q.INC'~~nYJ=^=:IT~~o^.77(cX*~~nI(>Mb[86$~~n[33T^O)2~~m?ad[A'%$)%~~mY;c+/BO4:~~m5SWYOd4a:&~~m90;[^Wc?F~~l5N?a3Y4Nb0(~~lYCQc9=C71X~~l^%a/LF(Z5[*~~l8]T^*=.2I1$~~jEHGO<KC2+$L0~~kUK0Q_%;C%)U$~~jE8./d2=QO)Z5~~kI<4c%$O>EdE%~~j=$<Ae'b5Q%c<~~kC'DR<#%Q/0H&~~j9420U$^CCcFF"
  | 0,true => eval% decZ6 "q57Hcc*~~qEUBde$~~qTDG&D~~pUL'QE7*~~pS8T_$O$~~o^^Z<_<<~~pE883A#(~~o0O[3EZ%$~~n+`$5]>K2~~n^HI:#9*R%~~n'=8ZPIRF~~nK(O)KU&A)~~mUebe*?P72$~~lE1C%=.GG53~~mMD6M'GQUJ%~~lM;cWI7aKPB~~m44OUV[_M4(~~l97E*JSEGI`~~mU6)H#)bJ)/~~l)QJ;X[Ld9S$~~kU=F@16EFLM7~~k5Q<E[c06?F*&~~kY1(L`&WV1(F~~kU>M)N4[V3(A(~~lKUEQBVb@V^~~jEE@aOQVGN]/1.~~j5(1GYa$W#5GC$~~i+Vc1e]^ePN_(4~~jJPCKAGBA^d2>%~~iS:DIAQ_)S?'/=~~iE]0cD5RB4eZ;W&~~hETULbe65YT:(WJ"
  | 1,false => eval% decZ6 "pF?+5O&$~~o>/>2A?1~~o%O[:LO2%~~nM8&]YRM=~~nE5N_T<01'~~mU*:3J+8SQ~~mE(O3#_#%:*~~m+..7/Z3O0$~~lQK.)VEa.%1~~l90$Y#E::b^$~~kMbA<J$E_IV7~~kE>QRe/Da3J^%~~kA^=4ZS*3@(A~~k@JQC#.</=)4'~~jCC3cFc+WSaHM~~j5_)`4eFUX$G$)~~i5:EXe*W^6W@]^~~i5'HJeZ1F9V5@:+~~hEI(+e]KR1)5<S2$~~h7e.de_Q`A#dZ50~~h=6*beP[+)%E5aL$~~gABY]eL?cO.E[;`3~~g=?XSeDS*?Q#?U9+%~~g+_@ee@Wd/&5@&>8~~gD6YdeDTY@3#;KZT%~~fR;FceD<T@$$5$GY=~~f?eX`ee(VDL'#1MAD&~~#^].ZeeeESV9#EV_9D~~f1;Neee#T0B$#9W1='~~UIS5eee6BKE)fNW%L~~E0ABdee*6c#BfK*2@(~~QPWbeee5Uc#%#U=:*U"
  | 1,true => 0x0
  | 2,false => eval% decZ6 "q56DW@~~rcC(Y'~~q9L%*Y~~rX%EM+~~qb^<^>$~~pMJ6`=3~~pEZA3;6%~~pa25MN;~~pb%D^:D&~~oUb+AO&G~~pHT`/7.(~~o=X>IR9V~~oE4c9A0:*~~oM$HF/4($~~nUX5*IL./~~n5<^F5)OC$~~n./B%`VR2~~nI.:0U6Fd$~~m5E$Y#;@.7~~n5VR&#/ZJ%~~n&`5#5`I<~~mE>M1$#^O:&~~m7$?(#E/.C~~mb[9=#U514'~~lU9(R$#CReJ~~mTKL*#5ZL8(~~lb'cFf%O7T~~lE)_;%#EW5I)~~l7UA/fIQ1`~~l5:1SfE$D%+~~l)R0&fb)_)$~~kV3#3f5*TT."
  | 2,true => 0x0
  | 3,false => eval% decZ6 "p[FH$~~r8'4*~~r`.9F~~rM;#=%~~q5X#U/~~q5X$9U~~qE$'U<&~~qb+#d3~~qU8#+%$~~pAP#UG'~~p+D$#_8~~pE4&#U;$~~p&*f_(~~p64fF>~~pdEf1S$~~p*$#E?*~~oE=%f[D~~oU)(fA+%~~nE`/f5*.~~o7<g^K~~oIVgEJ%~~n9N$f5e/~~n=D&gLS~~o>*g=(&~~nM4gE%2~~neEh&]~~nG($g'M&~~m=7%h64~~mUX'h1#$~~l5)/hI2'~~lE0:hUO6~~m=Qi%/$"
  | 3,true => 0x0
  | _,_ => 0
def readBase (t d : Nat) (i : Bool) := (packed t i >>> (416*(d-13))) % 2^416
def test (t : Nat) (i : Bool) := (List.range 32).all fun j =>
  decide (readBase t (13+j) i = base t (13+j) i)
def mass (u b k d : Nat) (i : Bool) :=
  if 13 ≤ d ∧ d ≤ 44 ∧ starts u b < 4 then
    (radix b^(k+d+1)*16^k)*readBase (starts u b) d i
  else capital registered u b k d false i
def upperFast (u b : Nat) (B : Rates) (f k d : Nat) :=
  let g := reducedGain B f
  roundUp (mass u b k d (decide (f=2)) * canon (k+d) (fun s => acc (flat g) ((s+1)*6))) (unit b (k+d))
def quick (u b : Nat) (B : Rates) (f k d : Nat) :=
  if d < 13 then arrival u b B f k d else upperFast u b B f k d
def checkFast (u b : Nat) (B : Rates) (A : Arrivals) (k f lo n : Nat) :=
  (List.range n).all fun j => decide (quick u b B f k (lo+j) ≤ A f k (lo+j))
abbrev QK3 (u b q D : Nat) (B C : Rates) (A : Arrivals) (k n : Nat) : Prop :=
  checkFast u b B A k 0 D n = true ∧ checkFast u b B A k 1 D n = true ∧
  checkFast u b B A k 2 D n = true ∧ checkLocal u b q D B C A k = true
theorem qk3_of (u b q D : Nat) (B C : Rates) (A : Arrivals) (k n : Nat)
    (h0 : checkFast u b B A k 0 D n = true := by decide +kernel)
    (h1 : checkFast u b B A k 1 D n = true := by decide +kernel)
    (h2 : checkFast u b B A k 2 D n = true := by decide +kernel)
    (hl : checkLocal u b q D B C A k = true := by decide +kernel) :
    QK3 u b q D B C A k n := ⟨h0, h1, h2, hl⟩
abbrev QKC3 (u b q D : Nat) (B C : Rates) (A : Arrivals) (k n : Nat) : Prop :=
  checkCheap u b B A k 0 D n 13 = true ∧ checkCheap u b B A k 1 D n 13 = true ∧
  checkCheap u b B A k 2 D n 13 = true ∧ checkLocal u b q D B C A k = true
theorem qkc3_of (u b q D : Nat) (B C : Rates) (A : Arrivals) (k n : Nat)
    (h0 : checkCheap u b B A k 0 D n 13 = true := by decide +kernel)
    (h1 : checkCheap u b B A k 1 D n 13 = true := by decide +kernel)
    (h2 : checkCheap u b B A k 2 D n 13 = true := by decide +kernel)
    (hl : checkLocal u b q D B C A k = true := by decide +kernel) :
    QKC3 u b q D B C A k n := ⟨h0, h1, h2, hl⟩
abbrev QW3 (u b q : Nat) (B : Rates) (Z : Nat) : Prop :=
  runHit (sharedBroad u b q B) Z 0 (q+1) 0 = true ∧
  runHit (sharedBroad u b q B) Z 0 (q+1) 1 = true ∧
  runHit (sharedBroad u b q B) Z 0 (q+1) 2 = true
theorem qw3_of (u b q : Nat) (B : Rates) (Z : Nat)
    (h0 : runHit (sharedBroad u b q B) Z 0 (q+1) 0 = true := by decide +kernel)
    (h1 : runHit (sharedBroad u b q B) Z 0 (q+1) 1 = true := by decide +kernel)
    (h2 : runHit (sharedBroad u b q B) Z 0 (q+1) 2 = true := by decide +kernel) :
    QW3 u b q B Z := ⟨h0, h1, h2⟩
abbrev QW2 (u b q : Nat) (B : Rates) (Z : Nat) : Prop :=
  runHit (sharedBroad u b q B) Z 0 (q+1) 1 = true ∧
  runHit (sharedBroad u b q B) Z 0 (q+1) 2 = true
theorem qw2_of (u b q : Nat) (B : Rates) (Z : Nat)
    (h1 : runHit (sharedBroad u b q B) Z 0 (q+1) 1 = true := by decide +kernel)
    (h2 : runHit (sharedBroad u b q B) Z 0 (q+1) 2 = true := by decide +kernel) :
    QW2 u b q B Z := ⟨h1, h2⟩
end Alias29.PairLite.Tape.P2Kernel.Tile.Mass
