import RetainRankTable2752

namespace RetainPacked2752.Lookup.Degree2From2To2
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

private theorem r00200t0 : directMatrix 16 2 0 0 2 false true false 0 =
    0 := by decide +kernel
private theorem r00200t1 : directMatrix 16 2 0 0 2 false true false 1 =
    0 := by decide +kernel
private theorem r00200t2 : directMatrix 16 2 0 0 2 false true false 2 =
    0 := by decide +kernel
private theorem r00200t3 : directMatrix 16 2 0 0 2 false true false 3 =
    0 := by decide +kernel
private def r00200 : Line 0 0 2 false false :=
  line 0 0 2 false false
    0
    0
    0
    0
    r00200t0 r00200t1 r00200t2 r00200t3
private theorem r00201t0 : directMatrix 16 2 0 0 2 false true true 0 =
    0 := by decide +kernel
private theorem r00201t1 : directMatrix 16 2 0 0 2 false true true 1 =
    0 := by decide +kernel
private theorem r00201t2 : directMatrix 16 2 0 0 2 false true true 2 =
    0 := by decide +kernel
private theorem r00201t3 : directMatrix 16 2 0 0 2 false true true 3 =
    0 := by decide +kernel
private def r00201 : Line 0 0 2 false true :=
  line 0 0 2 false true
    0
    0
    0
    0
    r00201t0 r00201t1 r00201t2 r00201t3
private theorem r00210t0 : directMatrix 16 2 0 0 2 true true false 0 =
    0 := by decide +kernel
private theorem r00210t1 : directMatrix 16 2 0 0 2 true true false 1 =
    0 := by decide +kernel
private theorem r00210t2 : directMatrix 16 2 0 0 2 true true false 2 =
    0 := by decide +kernel
private theorem r00210t3 : directMatrix 16 2 0 0 2 true true false 3 =
    0 := by decide +kernel
private def r00210 : Line 0 0 2 true false :=
  line 0 0 2 true false
    0
    0
    0
    0
    r00210t0 r00210t1 r00210t2 r00210t3
private theorem r00211t0 : directMatrix 16 2 0 0 2 true true true 0 =
    0 := by decide +kernel
private theorem r00211t1 : directMatrix 16 2 0 0 2 true true true 1 =
    0 := by decide +kernel
private theorem r00211t2 : directMatrix 16 2 0 0 2 true true true 2 =
    0 := by decide +kernel
private theorem r00211t3 : directMatrix 16 2 0 0 2 true true true 3 =
    0 := by decide +kernel
private def r00211 : Line 0 0 2 true true :=
  line 0 0 2 true true
    0
    0
    0
    0
    r00211t0 r00211t1 r00211t2 r00211t3
private def r002 : ∀ i h, Line 0 0 2 i h
  | false, false => r00200
  | false, true => r00201
  | true, false => r00210
  | true, true => r00211

private theorem r01100t0 : directMatrix 16 2 0 1 1 false true false 0 =
    0 := by decide +kernel
private theorem r01100t1 : directMatrix 16 2 0 1 1 false true false 1 =
    0 := by decide +kernel
private theorem r01100t2 : directMatrix 16 2 0 1 1 false true false 2 =
    0 := by decide +kernel
private theorem r01100t3 : directMatrix 16 2 0 1 1 false true false 3 =
    0 := by decide +kernel
private def r01100 : Line 0 1 1 false false :=
  line 0 1 1 false false
    0
    0
    0
    0
    r01100t0 r01100t1 r01100t2 r01100t3
private theorem r01101t0 : directMatrix 16 2 0 1 1 false true true 0 =
    0 := by decide +kernel
private theorem r01101t1 : directMatrix 16 2 0 1 1 false true true 1 =
    0 := by decide +kernel
private theorem r01101t2 : directMatrix 16 2 0 1 1 false true true 2 =
    0 := by decide +kernel
private theorem r01101t3 : directMatrix 16 2 0 1 1 false true true 3 =
    0 := by decide +kernel
private def r01101 : Line 0 1 1 false true :=
  line 0 1 1 false true
    0
    0
    0
    0
    r01101t0 r01101t1 r01101t2 r01101t3
private theorem r01110t0 : directMatrix 16 2 0 1 1 true true false 0 =
    0 := by decide +kernel
private theorem r01110t1 : directMatrix 16 2 0 1 1 true true false 1 =
    0 := by decide +kernel
private theorem r01110t2 : directMatrix 16 2 0 1 1 true true false 2 =
    0 := by decide +kernel
private theorem r01110t3 : directMatrix 16 2 0 1 1 true true false 3 =
    0 := by decide +kernel
private def r01110 : Line 0 1 1 true false :=
  line 0 1 1 true false
    0
    0
    0
    0
    r01110t0 r01110t1 r01110t2 r01110t3
private theorem r01111t0 : directMatrix 16 2 0 1 1 true true true 0 =
    0 := by decide +kernel
private theorem r01111t1 : directMatrix 16 2 0 1 1 true true true 1 =
    0 := by decide +kernel
private theorem r01111t2 : directMatrix 16 2 0 1 1 true true true 2 =
    0 := by decide +kernel
private theorem r01111t3 : directMatrix 16 2 0 1 1 true true true 3 =
    0 := by decide +kernel
private def r01111 : Line 0 1 1 true true :=
  line 0 1 1 true true
    0
    0
    0
    0
    r01111t0 r01111t1 r01111t2 r01111t3
private def r011 : ∀ i h, Line 0 1 1 i h
  | false, false => r01100
  | false, true => r01101
  | true, false => r01110
  | true, true => r01111

private theorem r02000t0 : directMatrix 16 2 0 2 0 false true false 0 =
    27875437372052551974771142152001841183551144719219998955344270752811349777094213747304447881554939890392051408315293418316334522256349873959205786866930864985507389440 := by decide +kernel
private theorem r02000t1 : directMatrix 16 2 0 2 0 false true false 1 =
    6652229914523622038740896598955520980761581832095639172296326475196062594020238705824814002134575243473698048748060037982011741501992169907448630012779624441385345024 := by decide +kernel
private theorem r02000t2 : directMatrix 16 2 0 2 0 false true false 2 =
    0 := by decide +kernel
private theorem r02000t3 : directMatrix 16 2 0 2 0 false true false 3 =
    0 := by decide +kernel
private def r02000 : Line 0 2 0 false false :=
  line 0 2 0 false false
    27875437372052551974771142152001841183551144719219998955344270752811349777094213747304447881554939890392051408315293418316334522256349873959205786866930864985507389440
    6652229914523622038740896598955520980761581832095639172296326475196062594020238705824814002134575243473698048748060037982011741501992169907448630012779624441385345024
    0
    0
    r02000t0 r02000t1 r02000t2 r02000t3
private theorem r02001t0 : directMatrix 16 2 0 2 0 false true true 0 =
    59700316953519938879995018706481655276586763798002668103674978185591484622217854851016426700260717745360895374091415732235338635374479767980705543548171740531505315840 := by decide +kernel
private theorem r02001t1 : directMatrix 16 2 0 2 0 false true true 1 =
    30328261868025412080322274582374981858955207987384853852229558338334456365317330957301907625683827274367665993577318314418954415190480181460530981523575364025706708992 := by decide +kernel
private theorem r02001t2 : directMatrix 16 2 0 2 0 false true true 2 =
    0 := by decide +kernel
private theorem r02001t3 : directMatrix 16 2 0 2 0 false true true 3 =
    0 := by decide +kernel
private def r02001 : Line 0 2 0 false true :=
  line 0 2 0 false true
    59700316953519938879995018706481655276586763798002668103674978185591484622217854851016426700260717745360895374091415732235338635374479767980705543548171740531505315840
    30328261868025412080322274582374981858955207987384853852229558338334456365317330957301907625683827274367665993577318314418954415190480181460530981523575364025706708992
    0
    0
    r02001t0 r02001t1 r02001t2 r02001t3
private theorem r02010t0 : directMatrix 16 2 0 2 0 true true false 0 =
    0 := by decide +kernel
private theorem r02010t1 : directMatrix 16 2 0 2 0 true true false 1 =
    0 := by decide +kernel
private theorem r02010t2 : directMatrix 16 2 0 2 0 true true false 2 =
    0 := by decide +kernel
private theorem r02010t3 : directMatrix 16 2 0 2 0 true true false 3 =
    0 := by decide +kernel
private def r02010 : Line 0 2 0 true false :=
  line 0 2 0 true false
    0
    0
    0
    0
    r02010t0 r02010t1 r02010t2 r02010t3
private theorem r02011t0 : directMatrix 16 2 0 2 0 true true true 0 =
    0 := by decide +kernel
private theorem r02011t1 : directMatrix 16 2 0 2 0 true true true 1 =
    0 := by decide +kernel
private theorem r02011t2 : directMatrix 16 2 0 2 0 true true true 2 =
    0 := by decide +kernel
private theorem r02011t3 : directMatrix 16 2 0 2 0 true true true 3 =
    0 := by decide +kernel
private def r02011 : Line 0 2 0 true true :=
  line 0 2 0 true true
    0
    0
    0
    0
    r02011t0 r02011t1 r02011t2 r02011t3
private def r020 : ∀ i h, Line 0 2 0 i h
  | false, false => r02000
  | false, true => r02001
  | true, false => r02010
  | true, true => r02011

def insert (b : Book) : Book :=
  let b := put b 0 0 2 r002
  let b := put b 0 1 1 r011
  let b := put b 0 2 0 r020
  b

end RetainPacked2752.Lookup.Degree2From2To2
