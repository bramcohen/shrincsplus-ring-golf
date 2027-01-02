import PairedDigits2752
import Uniform2754PairedHighTailCap
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Mass
open _root_.Alias29.PairedDigits
open FastRows
set_option maxHeartbeats 420000000
set_option maxRecDepth 83000
def term (t d : Nat) (i : Bool) (e : Nat) :=
  2 * (Bare.claim t d e false 1 i 0 +
       Bare.claim t d e false 1 i 1 + Bare.claim t d e false 1 i 2)
def base (t d : Nat) (i : Bool) := acc (term t d i) (d+1)
def packed (t : Nat) (i : Bool) : Nat :=
  match t,i with
  | 0,false => (eval% pairNat 72 "!(E4Rs6U!!!!.he[F{1xOH/i'+r)6,!!!!.+R',bA73*%5&$j/>!!!!.++JVuhk0f'w$i>!!!!.M(9{]+1Qw^G#5!!!!.)88gf,l[Yk?!!!!!,#rkwuDwvJ(!!!!!*MMd~1?;!!!!!!),W(^{tg!!!!.e</&Y#Q5Y8Y($XW$|P!!!!.V<lOEFRgHOW&[Q'x!!!!.R%G^^Kf5sX(%0Oe!!!!.|{@(,o*;D_A$%3!!!!/#,_YrJ$UTE;!!!!!!,:97~<Z+V(!!!!!!+'?PVd%xDU!!!!!*#5K4Ml2y!!!!/#N2.?L[^Wq%g(;D8yWk!!!!.5{965N:mv,*''IxGY!!!!/#MZk@3~N4RU}&#52~!!!!/#Kj?mNO~x@?q$:i!!!!.<<Oyhau0Dr$#'!!!!.#cAj?,/ACQG!!!!/#?PXcx=.,6~o+Cpk},1Ie=!!!!/#>#bA?dW{L8o*)%]/ODb<!!!!.U)+]V|fiV<^)#P+sB5{!!!!.(/XOB!w='f$'?_gc,!!!!/#%w3Jv;jHY](&(&a5!!!!.iU|}zv+uk7S%#;M!!!!/#J2u<x5Q>%M[#:!!!!.)Q&5E/g*$b&!!!!.CGDa*e*_hAu,#U?qw;)f_6")
  | 0,true => (eval% pairNat 72 "!)#$fl&rY!!!!!'Cf8i?!!!!/#+LNLUZai%xI&.2'+!!!!/#%:re]#s[+RY%%bg!!!!.&$<J[A}b!4c$#3!!!!.TL[BpQp7t^S!!!!!,1u~eMq7k^G!!!!!+&D@AMXTLo!!!!!*#9TPM,fk!!!!.pw^>^}Ks;'Q(BN+K_1!!!!.L!=<%1Kz=?['*ZqRJ!!!!.u]3A46yZ|kS&$?D9!!!!/##rF|exLGT7&$Y{!!!!.F!)@I5gf?9q#1!!!!.'N<k2FSGn$m!!!!!,#E6)aB0S&m!!!!.Bgr'YKh:[ka*Ar^Fbk16!!!!.i@.%fE'*#93))V[lgx<!!!!.o;b(er8%J&W(#pAcXI!!!!/#<|P=xV[q2jE&JaW|!!!!.kv,'NbGy9ie%+I)!!!!.kd:&Grl<5#I$$6!!!!.k!U1T|rUqSS!!!!/#.VyXy9F8Ze/,33a7.:j)H%!!!!.uHD74z7Frr$+%e+8%G1BE!!!!/#!q&sth^7arA)q&z1}w[!!!!/#GX>CLW_1KAW(44,Sb2!!!!/#P5&L'AX==ZE'%r@t~!!!!/#@K=UEaRJ1O*%rN/!!!!.+BB*6iNup'g$43!!!.he[F{1xOH/i/#3Up(R&P7Kd##%!!!/#00=SBrq(0<w.#9J?&R58DAR")
  | 1,false => (eval% pairNat 72 "!(/>=N6J!!!!.8}|.q[BXG&u'%2aqL!!!!.Q99ZM?lr.ZI%l]D!!!!/#(|sgzV@3bs3$4Q!!!!.<j@1}K<=b7i#&!!!!.#N*<i#49/;e!!!!!+Aa7*0~Xg!!!!!.3x_*~%fsY<c*({/L8d#_!!!!.7@8wuXri#',)#U%~.!E!!!!.#em*tzThKs/'AxDz$!!!!.hjAY8em+45C&(hZ)!!!!.BXICHK[3;Ku%#L:!!!!..N=4ph6xlOi#?!!!!.*{icDTsf=7h!!!!.eM~$z=Q[JGa,#tgw]r.Rl7!!!!/#C|$SKMpWYZ$*FKT$i:zv!!!!.3x(m~%JBT8w))Bl84i1!!!!.k:>Kz{vC6,e(#QG;Rs!!!!.0,V^B;8S?8A&>zIm!!!!/#L6bSJ[yD$T{%'cX!!!.Uk|=|.4Zmr(/#FG(KA<RY7&<$#0!!!/#8#DG:Msax5e.BU'd~}cr&/)!!!!/#Os)!SXgu#Wy,(AOc(G6em|!!!!._9jN|S7o,m[+#;,WqI4o=!!!!/#8Z.)gXI9eMq)9gB##)L!!!!.%%!k/a:}qZo(&Q5Nof!!!!,0gY_ZIIQcI&uBRM!!!/#?8l'.WkTjjg/#1h]_j,@_9vR%2pd!!!.|Oj,uhRXD}y.>'5rV]R;FSF$%,!!!/#PH&|L6J~E_$.w[.z,v1Ub1R!!!!.3x^~xF3wS]k,30!!Tiv6M~!!!!/#//Re9Kv>NlY+%00^8GjiT")
  | 1,true => 0x0
  | 2,false => (eval% pairNat 72 "!('&k1Ls!!!!!'#7keX!!!!.x4A|'p=<U4{%=BW!!!!.hmzNr>h}j/&$(/!!!!.Yj3v[Qg$$o&##!!!!,MnsCE|H!1?!!!!!++PCJ'!7Ma!!!!!*$)KBd|o[!!!!!(KZ+Yt(!!!!/#IU;+5%$H5N5'*dlI}!!!!/#E?!L~|[LHJ1&#qQ(!!!!/#(Iv'09bWW=?$F(!!!!.On^U{o?ZuYO#)!!!!.$=%hMmIb|nU!!!!!+MM{wBrvkm!!!!!**dCB9,dE!!!!.6&,8CaKC3(G)#jZ@,cc!!!!.Oi'#;o{G!g/'CBftn!!!!.#enM+F$4Kl$&(R>q!!!!.81gw~dDj%o;%#>x!!!!.s+m)6:AK7+k#:!!!!.)'r;Zx2JJ,}!!!!!,#G0#j%,|Si!!!!/#G|I9Hm~&R/a*;y>$qlhq!!!!..;%1v?m[7.w)&w35fX:!!!!.3.'J^8}Sqf{'{q(_M!!!!,#W*J(GU.Z1&4!QQ!!!!/#3s)Xh'a:}~A%%?q!!!!.=s*p<{}!lQ}#^!!!!.4#&W~;[Ob{3!!!!!,%=aZ~P[QXa!!!!.B96Yg:86%s!*]Bqn5TV1")
  | 2,true => 0x0
  | 3,false => (eval% pairNat 72 "!%U@a!!!!.+*D@:V&;,2U$'0!!!!.kP'Xsspy20g!!!!!,)(,m,a*4c3!!!!!*d:kc(}0c!!!!!)(99^X(e!!!!!'Z2=^/!!!!/#G|I9Hm~&R/a&'EJg!!!!,^j^>{'/%aq$R$!!!!.nSHD,*^'JBY#&!!!!,_4?2az(juO!!!!!+'aQcW/ud^!!!!!)ShH?GF5!!!!!(&]VteP!!!!.jj.stD>pDsK&J[&C!!!!,%>.3*YbpSO%%hI!!!!/#;;bW5(b*u=q#B!!!!.&Q$*D0zIkjk!!!!!+I/FB.x_B(!!!!!*%VeYZlT5!!!!.q3KzKblIe<Y(A*OJ!8!!!!.%NFsmgcc6$u'$mtY*!!!!+1YTH4s=$&%:V9!!!!.Uk|>^<oa*lo$$4!!!!.>XECa:(b:;/!!!!!,$UC^fHr,LY!!!!!*8AN2nVwM!!!!.It^G,KwFcn()#|_,9Mk!!!!,1>toQnQq,q'3H6)9!!!!*_I2IBeJU&#Q?*!!!!/#.VyX{}sdAA&$/U!!!!.87R%3f[@Z.c##")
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
end Alias29.PairLite.Tape.P2Kernel.Tile.Mass
