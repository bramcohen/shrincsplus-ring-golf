import RetainRankTable2752

namespace RetainPacked2752.Lookup.Degree1From0To1
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

private theorem r10000t0 : directMatrix 16 2 1 0 0 false true false 0 =
    9636459715408343387405843246710505728741969802576164968437478080831706243694459683167043095578516831549379697115791254469609990654602238751900792213652783854208 := by decide +kernel
private theorem r10000t1 : directMatrix 16 2 1 0 0 false true false 1 =
    0 := by decide +kernel
private theorem r10000t2 : directMatrix 16 2 1 0 0 false true false 2 =
    0 := by decide +kernel
private theorem r10000t3 : directMatrix 16 2 1 0 0 false true false 3 =
    0 := by decide +kernel
private def r10000 : Line 1 0 0 false false :=
  line 1 0 0 false false
    9636459715408343387405843246710505728741969802576164968437478080831706243694459683167043095578516831549379697115791254469609990654602238751900792213652783854208
    0
    0
    0
    r10000t0 r10000t1 r10000t2 r10000t3
private theorem r10001t0 : directMatrix 16 2 1 0 0 false true true 0 =
    290391238220014986858306876652341555180323017349012033775499896018737254972495947488862456639440519857372099916326727516257315775370013608237600257756603731803904 := by decide +kernel
private theorem r10001t1 : directMatrix 16 2 1 0 0 false true true 1 =
    0 := by decide +kernel
private theorem r10001t2 : directMatrix 16 2 1 0 0 false true true 2 =
    0 := by decide +kernel
private theorem r10001t3 : directMatrix 16 2 1 0 0 false true true 3 =
    0 := by decide +kernel
private def r10001 : Line 1 0 0 false true :=
  line 1 0 0 false true
    290391238220014986858306876652341555180323017349012033775499896018737254972495947488862456639440519857372099916326727516257315775370013608237600257756603731803904
    0
    0
    0
    r10001t0 r10001t1 r10001t2 r10001t3
private theorem r10010t0 : directMatrix 16 2 1 0 0 true true false 0 =
    0 := by decide +kernel
private theorem r10010t1 : directMatrix 16 2 1 0 0 true true false 1 =
    0 := by decide +kernel
private theorem r10010t2 : directMatrix 16 2 1 0 0 true true false 2 =
    0 := by decide +kernel
private theorem r10010t3 : directMatrix 16 2 1 0 0 true true false 3 =
    0 := by decide +kernel
private def r10010 : Line 1 0 0 true false :=
  line 1 0 0 true false
    0
    0
    0
    0
    r10010t0 r10010t1 r10010t2 r10010t3
private theorem r10011t0 : directMatrix 16 2 1 0 0 true true true 0 =
    0 := by decide +kernel
private theorem r10011t1 : directMatrix 16 2 1 0 0 true true true 1 =
    0 := by decide +kernel
private theorem r10011t2 : directMatrix 16 2 1 0 0 true true true 2 =
    0 := by decide +kernel
private theorem r10011t3 : directMatrix 16 2 1 0 0 true true true 3 =
    0 := by decide +kernel
private def r10011 : Line 1 0 0 true true :=
  line 1 0 0 true true
    0
    0
    0
    0
    r10011t0 r10011t1 r10011t2 r10011t3
private def r100 : ∀ i h, Line 1 0 0 i h
  | false, false => r10000
  | false, true => r10001
  | true, false => r10010
  | true, true => r10011

private theorem r00100t0 : directMatrix 16 2 0 0 1 false true false 0 =
    0 := by decide +kernel
private theorem r00100t1 : directMatrix 16 2 0 0 1 false true false 1 =
    0 := by decide +kernel
private theorem r00100t2 : directMatrix 16 2 0 0 1 false true false 2 =
    0 := by decide +kernel
private theorem r00100t3 : directMatrix 16 2 0 0 1 false true false 3 =
    0 := by decide +kernel
private def r00100 : Line 0 0 1 false false :=
  line 0 0 1 false false
    0
    0
    0
    0
    r00100t0 r00100t1 r00100t2 r00100t3
private theorem r00101t0 : directMatrix 16 2 0 0 1 false true true 0 =
    0 := by decide +kernel
private theorem r00101t1 : directMatrix 16 2 0 0 1 false true true 1 =
    0 := by decide +kernel
private theorem r00101t2 : directMatrix 16 2 0 0 1 false true true 2 =
    0 := by decide +kernel
private theorem r00101t3 : directMatrix 16 2 0 0 1 false true true 3 =
    0 := by decide +kernel
private def r00101 : Line 0 0 1 false true :=
  line 0 0 1 false true
    0
    0
    0
    0
    r00101t0 r00101t1 r00101t2 r00101t3
private theorem r00110t0 : directMatrix 16 2 0 0 1 true true false 0 =
    0 := by decide +kernel
private theorem r00110t1 : directMatrix 16 2 0 0 1 true true false 1 =
    0 := by decide +kernel
private theorem r00110t2 : directMatrix 16 2 0 0 1 true true false 2 =
    0 := by decide +kernel
private theorem r00110t3 : directMatrix 16 2 0 0 1 true true false 3 =
    0 := by decide +kernel
private def r00110 : Line 0 0 1 true false :=
  line 0 0 1 true false
    0
    0
    0
    0
    r00110t0 r00110t1 r00110t2 r00110t3
private theorem r00111t0 : directMatrix 16 2 0 0 1 true true true 0 =
    0 := by decide +kernel
private theorem r00111t1 : directMatrix 16 2 0 0 1 true true true 1 =
    0 := by decide +kernel
private theorem r00111t2 : directMatrix 16 2 0 0 1 true true true 2 =
    0 := by decide +kernel
private theorem r00111t3 : directMatrix 16 2 0 0 1 true true true 3 =
    0 := by decide +kernel
private def r00111 : Line 0 0 1 true true :=
  line 0 0 1 true true
    0
    0
    0
    0
    r00111t0 r00111t1 r00111t2 r00111t3
private def r001 : ∀ i h, Line 0 0 1 i h
  | false, false => r00100
  | false, true => r00101
  | true, false => r00110
  | true, true => r00111

private theorem r01000t0 : directMatrix 16 2 0 1 0 false true false 0 =
    0 := by decide +kernel
private theorem r01000t1 : directMatrix 16 2 0 1 0 false true false 1 =
    0 := by decide +kernel
private theorem r01000t2 : directMatrix 16 2 0 1 0 false true false 2 =
    0 := by decide +kernel
private theorem r01000t3 : directMatrix 16 2 0 1 0 false true false 3 =
    0 := by decide +kernel
private def r01000 : Line 0 1 0 false false :=
  line 0 1 0 false false
    0
    0
    0
    0
    r01000t0 r01000t1 r01000t2 r01000t3
private theorem r01001t0 : directMatrix 16 2 0 1 0 false true true 0 =
    0 := by decide +kernel
private theorem r01001t1 : directMatrix 16 2 0 1 0 false true true 1 =
    0 := by decide +kernel
private theorem r01001t2 : directMatrix 16 2 0 1 0 false true true 2 =
    0 := by decide +kernel
private theorem r01001t3 : directMatrix 16 2 0 1 0 false true true 3 =
    0 := by decide +kernel
private def r01001 : Line 0 1 0 false true :=
  line 0 1 0 false true
    0
    0
    0
    0
    r01001t0 r01001t1 r01001t2 r01001t3
private theorem r01010t0 : directMatrix 16 2 0 1 0 true true false 0 =
    0 := by decide +kernel
private theorem r01010t1 : directMatrix 16 2 0 1 0 true true false 1 =
    0 := by decide +kernel
private theorem r01010t2 : directMatrix 16 2 0 1 0 true true false 2 =
    0 := by decide +kernel
private theorem r01010t3 : directMatrix 16 2 0 1 0 true true false 3 =
    0 := by decide +kernel
private def r01010 : Line 0 1 0 true false :=
  line 0 1 0 true false
    0
    0
    0
    0
    r01010t0 r01010t1 r01010t2 r01010t3
private theorem r01011t0 : directMatrix 16 2 0 1 0 true true true 0 =
    0 := by decide +kernel
private theorem r01011t1 : directMatrix 16 2 0 1 0 true true true 1 =
    0 := by decide +kernel
private theorem r01011t2 : directMatrix 16 2 0 1 0 true true true 2 =
    0 := by decide +kernel
private theorem r01011t3 : directMatrix 16 2 0 1 0 true true true 3 =
    0 := by decide +kernel
private def r01011 : Line 0 1 0 true true :=
  line 0 1 0 true true
    0
    0
    0
    0
    r01011t0 r01011t1 r01011t2 r01011t3
private def r010 : ∀ i h, Line 0 1 0 i h
  | false, false => r01000
  | false, true => r01001
  | true, false => r01010
  | true, true => r01011

def insert (b : Book) : Book :=
  let b := put b 1 0 0 r100
  let b := put b 0 0 1 r001
  let b := put b 0 1 0 r010
  b

end RetainPacked2752.Lookup.Degree1From0To1
