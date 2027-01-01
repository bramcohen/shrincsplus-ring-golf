import ImageStreamCodec2752
import Alias29HeaderNumeric
namespace Alias29.Header.Price
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 100000
private def restoreTilts (ds : List Nat) : List Nat := Id.run do
  let mut prev := 0
  let mut rest := ds
  let mut result := []
  for _ in [:63] do
    let mut x := 0
    for j in [:49] do
      let d := ((prev >>> (9*j)) + rest.headD 0) % 512
      x := x + (d <<< (9*j))
      rest := rest.drop 1
    prev := x
    result := x :: result
  return result.reverse

set_option maxHeartbeats 120000000 in
def tilts : List ℕ := (eval% restoreTilts (Alias29.Streams.decodeShort "0rUag00IC2+5iCn+R^}40N^aO2*?1<0Mr2G0Z_^S#0d5P`Tzg{<N(AZ0SM~>=>g~g^8wbx0AdX40O$bb0LuZ#0l@+8Bmn~L0reySA%g(-Bxk(<Tnys?;sD?P*8$f7*a7b>0VrDp_5t|;_#|Hf`T_B{0AdW@0NnuF0NnxI0p0=dBuN1ABv%0TG+O}pBwHu}0Q)3uvjQRt*#Ou8;sN3T;{oz40XSPI0Vr1}11JFi{3I2t0nH#;1=j%80OkQG0bpAI`!u&GSvUaz`Jez|2u%S!0WksC0M;gb0O%$k0O=+nC;<TXECD!MII}1NKmh>#oB(199RU~t69I|=m;s|CR|4t*>m*kI^mJP&0XS7K1pxgl1pxYVVG0ZZ2mu8Fx&gfbz$8}y>?8w&1YRgv0Qh`cFjG(gU||XZ0sjE}0LlT(0nQ{@0PQ3JC|LmYbhjv1U{wJAL<0c(L}3E^0Qe`B0@DH2Cffk*FE=n-0Qff9C;?Dg0R2S`KwD5_Ca(YhC;<lZ0P+CZ0o)`3Lp3m4F%w!NFja8B0RA*vFaaPT0^b4PGywqcBv}CPWLr41Y0F4eSX($@0P!SMGm!xGF4+M1PmwC&K)FeENK05{P+>4vXj^cxI8RA)XuAOaGzTjYIT1)(NMUeaKwDT@0RL3O0Qx)uP*qXAKnr|XGy_l#0RJQ{d+lJiam@h#L<L9<K_xIzdpn%~wtXc$4LD(2J1~7nwP3eM4>$o}4=6cES$w->t3XLuYe_YIYg_?HpJCTP0YD*0!+wKwXITwmK|pOVPkJdxNl|}!by(X#Pn!YAKxJvsKnYj@K*N4@L|<C%SaEP;Xkh^VY`0(qSXohrc?o>6TmgK&TrmLsBm;c0R@-7fSYvthr2x2L<9NqY(|osQyL~Hc89UQhw^%iBV__j^C16==mwxknyJHW0w|r%It9)~^0JwM?T6+NfOc`)5eo1^|Q6*Rr%K!o(QGFS}0Cq~Py8xzs%~gkdwOkK=EnYV;!+b-m0{m&`c*Al*rvxs2CAI;~V7p4!wE$wF1oVXpxU~U#jR}Zw5q%|mUwpq*SBDAkc*B2reg#k;I!Apae5;!Zq)=acVQisb6<BMN1z3R$KAQkaU_p4tL4!f#Fkyd7X5UzKPzyK#G2=3+C}B{Kc(F(sXj@1NIA4Vj*jTq%OK5SG4Dvu<IU#`#D1P01y>M4ZUoZtQVF3AjEl|U&00J=|D8B&vBw>96oB%{v2Ur1v6CfaA0QXd}a1CHhS#eNfgA*z!zX19~VPH*3QBX}l32?hGVJKZ7V*vF}e^5<OKamc&KnXYvg%gH@5p;nN)G!fPLvWc`OF#)o0fP}3G2;RN0QV#V" (List.replicate 3087 2)))
def tilt (q i : ℕ) := tilts.getD (q-16) 0 / 512^i % 512
def computed (q : ℕ) :=
  [price q 16 0 0 (tilt q 0),price q 32 0 0 (tilt q 1),
    row q (fun h e => tilt q (2+3*h+e))]

set_option maxHeartbeats 120000000 in
def rates : List (List ℕ) := (eval%
  List.replicate 16 [0,0,0] ++
  ((List.range 63).map fun j => computed (16+j)) ++
  ((List.range 20).map fun j => [avoid (79+j) 16, avoid (79+j) 32, avoid (79+j) 64]))
def ticket (q k : ℕ) := rates[q]?.getD [] |>.getD k 0
theorem cert16 : computed 16 = rates.getD 16 [] := by decide +kernel
theorem cert17 : computed 17 = rates.getD 17 [] := by decide +kernel
theorem cert18 : computed 18 = rates.getD 18 [] := by decide +kernel
theorem cert19 : computed 19 = rates.getD 19 [] := by decide +kernel
theorem cert20 : computed 20 = rates.getD 20 [] := by decide +kernel
theorem cert21 : computed 21 = rates.getD 21 [] := by decide +kernel
theorem cert22 : computed 22 = rates.getD 22 [] := by decide +kernel
theorem cert23 : computed 23 = rates.getD 23 [] := by decide +kernel
theorem cert24 : computed 24 = rates.getD 24 [] := by decide +kernel
theorem cert25 : computed 25 = rates.getD 25 [] := by decide +kernel
theorem cert26 : computed 26 = rates.getD 26 [] := by decide +kernel
theorem cert27 : computed 27 = rates.getD 27 [] := by decide +kernel
theorem cert28 : computed 28 = rates.getD 28 [] := by decide +kernel
theorem cert29 : computed 29 = rates.getD 29 [] := by decide +kernel
theorem cert30 : computed 30 = rates.getD 30 [] := by decide +kernel
theorem cert31 : computed 31 = rates.getD 31 [] := by decide +kernel
theorem cert32 : computed 32 = rates.getD 32 [] := by decide +kernel
theorem cert33 : computed 33 = rates.getD 33 [] := by decide +kernel
theorem cert34 : computed 34 = rates.getD 34 [] := by decide +kernel
theorem cert35 : computed 35 = rates.getD 35 [] := by decide +kernel
theorem cert36 : computed 36 = rates.getD 36 [] := by decide +kernel
theorem cert37 : computed 37 = rates.getD 37 [] := by decide +kernel
theorem cert38 : computed 38 = rates.getD 38 [] := by decide +kernel
theorem cert39 : computed 39 = rates.getD 39 [] := by decide +kernel
theorem cert40 : computed 40 = rates.getD 40 [] := by decide +kernel
theorem cert41 : computed 41 = rates.getD 41 [] := by decide +kernel
theorem cert42 : computed 42 = rates.getD 42 [] := by decide +kernel
theorem cert43 : computed 43 = rates.getD 43 [] := by decide +kernel
theorem cert44 : computed 44 = rates.getD 44 [] := by decide +kernel
theorem cert45 : computed 45 = rates.getD 45 [] := by decide +kernel
theorem cert46 : computed 46 = rates.getD 46 [] := by decide +kernel
theorem cert47 : computed 47 = rates.getD 47 [] := by decide +kernel
theorem cert48 : computed 48 = rates.getD 48 [] := by decide +kernel
theorem cert49 : computed 49 = rates.getD 49 [] := by decide +kernel
theorem cert50 : computed 50 = rates.getD 50 [] := by decide +kernel
theorem cert51 : computed 51 = rates.getD 51 [] := by decide +kernel
theorem cert52 : computed 52 = rates.getD 52 [] := by decide +kernel
theorem cert53 : computed 53 = rates.getD 53 [] := by decide +kernel
theorem cert54 : computed 54 = rates.getD 54 [] := by decide +kernel
theorem cert55 : computed 55 = rates.getD 55 [] := by decide +kernel
theorem cert56 : computed 56 = rates.getD 56 [] := by decide +kernel
theorem cert57 : computed 57 = rates.getD 57 [] := by decide +kernel
theorem cert58 : computed 58 = rates.getD 58 [] := by decide +kernel
theorem cert59 : computed 59 = rates.getD 59 [] := by decide +kernel
theorem cert60 : computed 60 = rates.getD 60 [] := by decide +kernel
theorem cert61 : computed 61 = rates.getD 61 [] := by decide +kernel
theorem cert62 : computed 62 = rates.getD 62 [] := by decide +kernel
theorem cert63 : computed 63 = rates.getD 63 [] := by decide +kernel
theorem cert64 : computed 64 = rates.getD 64 [] := by decide +kernel
theorem cert65 : computed 65 = rates.getD 65 [] := by decide +kernel
theorem cert66 : computed 66 = rates.getD 66 [] := by decide +kernel
theorem cert67 : computed 67 = rates.getD 67 [] := by decide +kernel
theorem cert68 : computed 68 = rates.getD 68 [] := by decide +kernel
theorem cert69 : computed 69 = rates.getD 69 [] := by decide +kernel
theorem cert70 : computed 70 = rates.getD 70 [] := by decide +kernel
theorem cert71 : computed 71 = rates.getD 71 [] := by decide +kernel
theorem cert72 : computed 72 = rates.getD 72 [] := by decide +kernel
theorem cert73 : computed 73 = rates.getD 73 [] := by decide +kernel
theorem cert74 : computed 74 = rates.getD 74 [] := by decide +kernel
theorem cert75 : computed 75 = rates.getD 75 [] := by decide +kernel
theorem cert76 : computed 76 = rates.getD 76 [] := by decide +kernel
theorem cert77 : computed 77 = rates.getD 77 [] := by decide +kernel
theorem cert78 : computed 78 = rates.getD 78 [] := by decide +kernel
theorem checks {q : ℕ} (lo : 16 ≤ q) (hi : q ≤ 78) :
    computed q = rates.getD q [] := by
  interval_cases q
  · exact cert16
  · exact cert17
  · exact cert18
  · exact cert19
  · exact cert20
  · exact cert21
  · exact cert22
  · exact cert23
  · exact cert24
  · exact cert25
  · exact cert26
  · exact cert27
  · exact cert28
  · exact cert29
  · exact cert30
  · exact cert31
  · exact cert32
  · exact cert33
  · exact cert34
  · exact cert35
  · exact cert36
  · exact cert37
  · exact cert38
  · exact cert39
  · exact cert40
  · exact cert41
  · exact cert42
  · exact cert43
  · exact cert44
  · exact cert45
  · exact cert46
  · exact cert47
  · exact cert48
  · exact cert49
  · exact cert50
  · exact cert51
  · exact cert52
  · exact cert53
  · exact cert54
  · exact cert55
  · exact cert56
  · exact cert57
  · exact cert58
  · exact cert59
  · exact cert60
  · exact cert61
  · exact cert62
  · exact cert63
  · exact cert64
  · exact cert65
  · exact cert66
  · exact cert67
  · exact cert68
  · exact cert69
  · exact cert70
  · exact cert71
  · exact cert72
  · exact cert73
  · exact cert74
  · exact cert75
  · exact cert76
  · exact cert77
  · exact cert78
theorem high : ∀ q : Fin 20, ∀ k : Fin 3,
    ticket (79+q.val) k = avoid (79+q.val) (16*2^k.val) := by decide +kernel
theorem low : ∀ q : Fin 16, ∀ k : Fin 3, ticket q k = 0 := by decide +kernel
#print axioms cert16
#print axioms cert17
#print axioms cert18
#print axioms cert19
#print axioms cert20
#print axioms cert21
#print axioms cert22
#print axioms cert23
#print axioms cert24
#print axioms cert25
#print axioms cert26
#print axioms cert27
#print axioms cert28
#print axioms cert29
#print axioms cert30
#print axioms cert31
#print axioms cert32
#print axioms cert33
#print axioms cert34
#print axioms cert35
#print axioms cert36
#print axioms cert37
#print axioms cert38
#print axioms cert39
#print axioms cert40
#print axioms cert41
#print axioms cert42
#print axioms cert43
#print axioms cert44
#print axioms cert45
#print axioms cert46
#print axioms cert47
#print axioms cert48
#print axioms cert49
#print axioms cert50
#print axioms cert51
#print axioms cert52
#print axioms cert53
#print axioms cert54
#print axioms cert55
#print axioms cert56
#print axioms cert57
#print axioms cert58
#print axioms cert59
#print axioms cert60
#print axioms cert61
#print axioms cert62
#print axioms cert63
#print axioms cert64
#print axioms cert65
#print axioms cert66
#print axioms cert67
#print axioms cert68
#print axioms cert69
#print axioms cert70
#print axioms cert71
#print axioms cert72
#print axioms cert73
#print axioms cert74
#print axioms cert75
#print axioms cert76
#print axioms cert77
#print axioms cert78
#print axioms checks
#print axioms high
#print axioms low
end Alias29.Header.Price
