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
def tilts : List ℕ := (eval% restoreTilts (Alias29.Streams.decode "0rUag00IC2+5iCn+R^}40N{cEwg|`o%>dK@<pEI20K^pb0Qvv`0ptM00K@?60qFtg0rLUY!~kL%>Hz2f<^an9#{t0s?g8!r?E&=x^#Sw&_W|j?0AdW|0OA1P0M`N60oVcWfdB%609*?80r>&=0rvs=0r9v1Viev0-2mGF-2vSJ-U09d@d5Dx_5t>U09*q20s4Xf0s#Af0LrrhA`006*Z|@I;sN6U@__&Xg#cWE00MykSb+cpf&c;n`~mi?0AdH(0M`K30OkRJ00NHyT!8>ugaBLs{DuGm0QsN*ViHXOJpnNR*Z|f5)BxxK=mF^g^MU{Z0QZ3a0)+rvg#fgQ0A2$80sWi+ViX+#7y%OjiUF7bqXFpw>H+Hk^8xge09=Rwx&Zxy00x2p2m<{9`jh}-5DWnb0R;iN0lfjh0qX(m0qcVVT!H{v0Qi~!Tmb!v00NQ#Vh{oW{{Z{|$^py)&H?NJ?E&qA09pX`i2%5Z09ud$RsjBp00aR0hyY>?`vCX=_5jlX)dAN5?STV0g8*ED0(=1Xg93hs09=Ovw2A<_0RD{tWPt*(004mi0toW}@&MWa+yUH&12%&IT!R4=hXN#t0T7b_z<~e)h5!f#{sH^}-vQu+00IQ?0q+6ujR0JS0@{rM%#8q6ivV1R0Ad310q}zZl7a*50QQ3bT!;Y_0Q!dlfQbQii2zKC0A`H<VuJu!j{sbi0J4PuP=^6@lmNT{|Aqj50QrRh5`zG^j{@M60AQ8?xB~wH|BC>`fdrz90Jx9>f&l)J0nU&Bv;hB(01g8G0sWH$?u!C~j{(k(0S*BFivSLZ0Vab4ppOGQp#Zj>0Vae1!~pz}13ZNSc!>fom;hV=|AhbojQ|jc0bl_9nE<?#0eFW1N{s+)i2*i~0c@E86o>#q0RN8w#DxHOhX8Di0)(RgXo~?3j{-u80B(Z;a*YBikpQ@h0f3JIc9Q_yhXkaX0mz2|9+3gkjsYkD|BnE~nF4l{00sd6ivV(!0A!5-Vvqn#0RNK!29E$*ivfs}0Sc1<vW)<sodCX$05Sso0so%>vXTQ{0RE2wERg~Br2x2-1Gbd`hKmE#nE<$(0B)TC8ifPYi2@>*0a%s+hyebX0LqU5T9E^olLGXY0KAa{5T^jRn*pAg0CcecxS0S_iv)y|05X>X?wtWJj|BRS1N^f90+|6mp8yiP0A2w7uK+@&0?vg6ypI8VtpLW41;&dA&aVLqqXHa<2+pMfLZt*Qj{zpV0xFRLq=^Rxod9CF1oVXpxU~U#jR}a401~hPCIJ4M1+<R`fP)G~rvr?a0tSx(<cJMy0Q{>0j+qLii3SRf0Ai~JmXQk(lLc6T3_hCxN{s+Ql>o?(3`T|vb^!aI15Anuo&f)k3Q~^=8ifi<f)I89`;7qXmk8RA3l@tC$c+y2g%H?{24;~8P?rfnj{w4n4yJ++h5-7V1Z0y7dXo)eiwkOm0Ac|7fdDR@3@ohx0)-Hif)g$P`HKMrr2tZm5WtTPVuTYQ0{a2?lnwp>|Caz(ixD7^4|0PODuMvO0{Q{>l>q380aA|;W|R-g0R4#%K7s&V0{H>;g9Ct%5*UpT3W*N5kq*L%5)gzD$N>6*5Y&qhw3QFAjS@<W61<BMx`PoIgaPCN008%Z7rF" (List.replicate 3087 2)))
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
