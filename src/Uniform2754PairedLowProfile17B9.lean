import Uniform2754PairedLowProfile17B7
import ShrinkProfile2752
import Uniform2754PairedLowCompact
namespace Alias29.PairLite.Tape.P1.Compact.Profile17B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
open ShrinkProfile2752
def low : Table := fun k d i => (capital registered 16 9 k d false i, slab registered 16 9 k d false i)
def wide : Table := fun k d i => (capital registered 16 9 k d true i, slab registered 16 9 k d true i)
private def n0 (s : String) := b91Nat s 0
private def m (n : Nat) (i : Bool) (g w z : Nat) := restore (20*n+365) (3*n+3) g w (if i then (((1<<<(3*n))-1)/7)*4 else (1<<<(3*n+1))-1) z
private def g0 := eval% n0 "By'uLwYnt)k;hhV))>Vq%=`ivV]:Q"
private def g1 := eval% n0 "$Eg7WnaG=R?/($#8<=4;F,0`(]:Q"
private def g2 := eval% n0 "(Pys?<bW0(6P8'#v*.f&RHV]:Q"
private def g3 := eval% n0 "*g$8.8_L|<5VyKG$RW^e#WIKfG2(]:Q"
private def g4 := eval% n0 "9~jO7+g<T8n{u4&Z@Nu2(]:Q"
private def g5 := eval% n0 "'/6_fM$3qTvE3&#ampTk0?I|4shQ"
private def g6 := eval% n0 "|~*wqFz+0x=rVe2I;vV]:Q"
private def g7 := eval% n0 "$%m2bDhlM^8Bl;:a66tcT)q~>ebshQ"
private def g8 := eval% n0 "4PoZvo'dH3[Na0%d9D3.U7bshQ"
private def g9 := eval% n0 ";6&aBbzDvmXcn@3'Uex0$e:A43N4shQ"
private def g10 := eval% n0 "f~@K^>6nZcMuaT.mzJaN4shQ"
private def g11 := eval% n0 "%x|;iU2p<JjrXc0O9lebshQ"
open Profile17B7.Z
def high : Table := fun k d i =>
  let f := m (k+d) i
  match k,d,i with
  | 0,8,false => f 0x39d079469bca404d826f8e0148000 52 p0
  | 0,8,true => f 0xe741e51a6f29013609be3805200000 47 p1
  | 0,9,false => f 0x392a41e9f0ca5ad4a3988d4904510000 59 p2
  | 0,9,true => f 0x809f144e5dc74c5e70173de449b6400000 50 p3
  | 0,10,false => f 0x3885e86c7036150f804236b2d2649720000 65 p4
  | 0,10,true => f 0xa991b94550a23f2e80c6a418772dc5600000 60 p5
  | 0,11,false => f 0x37e3677038737992f3b178559047b5ed840000 72 p6
  | 0,11,true => f 0x37e3677038737992f3b178559047b5ed8400000 69 p7
  | 0,12,false => f (g6<<<19) 78 p8
  | 0,12,true => f (g11<<<33) 64 p9
  | 0,13,false => f (g4<<<20) 85 p10
  | 0,13,true => f (g10<<<36) 69 p11
  | 0,14,false => f (g2<<<21) 91 p12
  | 0,14,true => f (g2<<<39) 75 p13
  | 0,15,false => f (g1<<<22) 98 p14
  | 0,15,true => f (g5<<<40) 81 p15
  | 0,16,false => f (g0<<<23) 104 p16
  | 0,16,true => f (g0<<<43) 87 p17
  | 0,17,false => f (g3<<<24) 111 p18
  | 0,17,true => f (eval% b91Nat "jZ/$%(q+fIi+KyQ1`2jH(0g|TRHV]:Q" 42) 93 p19
  | 1,8,false => f 0x1c9520f4f8652d6a51cc46a482288000 56 p20
  | 1,8,true => f 0x725483d3e194b5a947311a9208a200000 51 p21
  | 1,9,false => f 0x1c42f436381b0a87c0211b5969324b90000 62 p22
  | 1,9,true => f 0x3f96a579fe3cd7b1704a7d892cb12a0400000 54 p23
  | 1,10,false => f 0x1bf1b3b81c39bcc979d8bc2ac823daf6c20000 69 p24
  | 1,10,true => f 0x53d51b2854ad365c6d8a3480586b90e44600000 64 p25
  | 1,11,false => f (g6<<<18) 76 p26
  | 1,11,true => f (g6<<<22) 72 p27
  | 1,12,false => f (g4<<<19) 82 p28
  | 1,12,true => f (g10<<<33) 68 p29
  | 1,13,false => f (g2<<<20) 89 p30
  | 1,13,true => f (g8<<<36) 73 p31
  | 1,14,false => f (g1<<<21) 95 p32
  | 1,14,true => f (g1<<<39) 79 p33
  | 1,15,false => f (g0<<<22) 102 p34
  | 1,15,true => f (g7<<<40) 85 p35
  | 1,16,false => f (g3<<<23) 108 p36
  | 1,16,true => f (g3<<<43) 91 p37
  | 2,8,false => f 0xe217a1b1c0d8543e0108dacb49925c8000 60 p38
  | 2,8,true => f 0x3885e86c7036150f804236b2d26497200000 54 p39
  | 2,9,false => f 0xdf8d9dc0e1cde64bcec5e156411ed7b610000 66 p40
  | 2,9,true => f (eval% b91Nat "G5^30U}&;3@C%=`ivV]:Q" 22) 58 p41
  | 2,10,false => f 0xdd0ae69b5744b655b4d3686e69239f09e4920000 73 p42
  | 2,10,true => f (g11<<<21) 68 p43
  | 2,11,false => f (g4<<<18) 80 p44
  | 2,11,true => f (g4<<<22) 76 p45
  | 2,12,false => f (g2<<<19) 86 p46
  | 2,12,true => f (g8<<<33) 72 p47
  | 2,13,false => f (g1<<<20) 93 p48
  | 2,13,true => f (g5<<<36) 77 p49
  | 2,14,false => f (g0<<<21) 99 p50
  | 2,14,true => f (g0<<<39) 83 p51
  | 2,15,false => f (g3<<<22) 106 p52
  | 2,15,true => f (g9<<<40) 89 p53
  | 3,8,false => f 0x6fc6cee070e6f325e762f0ab208f6bdb08000 64 p54
  | 3,8,true => f 0x1bf1b3b81c39bcc979d8bc2ac823daf6c200000 58 p55
  | 3,9,false => f 0x6e85734daba25b2ada69b4373491cf84f2490000 70 p56
  | 3,9,true => f (eval% b91Nat "+lvl=^PQn>AXi)IKfG2(]:Q" 22) 62 p57
  | 3,10,false => f (g4<<<17) 77 p58
  | 3,10,true => f (g10<<<21) 72 p59
  | 3,11,false => f (g2<<<18) 83 p60
  | 3,11,true => f (g2<<<22) 80 p61
  | 3,12,false => f (g1<<<19) 90 p62
  | 3,12,true => f (g5<<<33) 76 p63
  | 3,13,false => f (g0<<<20) 97 p64
  | 3,13,true => f (g7<<<36) 81 p65
  | 3,14,false => f (g3<<<21) 103 p66
  | 3,14,true => f (g3<<<39) 87 p67
  | 4,8,false => f 0x3742b9a6d5d12d956d34da1b9a48e7c279248000 68 p68
  | 4,8,true => f (g6<<<21) 62 p69
  | 4,9,false => f (g4<<<16) 74 p70
  | 4,9,true => f (eval% b91Nat "%5|z@vs]Lo*Gc$ZDJq>$HV]:Q" 22) 66 p71
  | 4,10,false => f (g2<<<17) 81 p72
  | 4,10,true => f (g8<<<21) 76 p73
  | 4,11,false => f (g1<<<18) 87 p74
  | 4,11,true => f (g1<<<22) 84 p75
  | 4,12,false => f (g0<<<19) 94 p76
  | 4,12,true => f (g7<<<33) 80 p77
  | 4,13,false => f (g3<<<20) 101 p78
  | 4,13,true => f (g9<<<36) 85 p79
  | 5,8,false => f (g4<<<15) 72 p80
  | 5,8,true => f (g4<<<21) 66 p81
  | 5,9,false => f (g2<<<16) 78 p82
  | 5,9,true => f (eval% b91Nat "UPOofN2.6RqJ#H+,e)QC^`(]:Q" 22) 70 p83
  | 5,10,false => f (g1<<<17) 85 p84
  | 5,10,true => f (g5<<<21) 80 p85
  | 5,11,false => f (g0<<<18) 91 p86
  | 5,11,true => f (g0<<<22) 88 p87
  | 5,12,false => f (g3<<<19) 98 p88
  | 5,12,true => f (g9<<<33) 84 p89
  | _,_,_ => (0,0)
def data : Data := ⟨low,high,wide⟩
end Alias29.PairLite.Tape.P1.Compact.Profile17B9
