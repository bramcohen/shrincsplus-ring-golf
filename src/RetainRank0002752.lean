import RetainRankTable2752

namespace RetainPacked2752.Lookup.Degree0From0To0
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

private theorem r00000t0 : directMatrix 16 2 0 0 0 false true false 0 =
    0 := by decide +kernel
private theorem r00000t1 : directMatrix 16 2 0 0 0 false true false 1 =
    0 := by decide +kernel
private theorem r00000t2 : directMatrix 16 2 0 0 0 false true false 2 =
    0 := by decide +kernel
private theorem r00000t3 : directMatrix 16 2 0 0 0 false true false 3 =
    0 := by decide +kernel
private def r00000 : Line 0 0 0 false false :=
  line 0 0 0 false false
    0
    0
    0
    0
    r00000t0 r00000t1 r00000t2 r00000t3
private theorem r00001t0 : directMatrix 16 2 0 0 0 false true true 0 =
    0 := by decide +kernel
private theorem r00001t1 : directMatrix 16 2 0 0 0 false true true 1 =
    0 := by decide +kernel
private theorem r00001t2 : directMatrix 16 2 0 0 0 false true true 2 =
    0 := by decide +kernel
private theorem r00001t3 : directMatrix 16 2 0 0 0 false true true 3 =
    0 := by decide +kernel
private def r00001 : Line 0 0 0 false true :=
  line 0 0 0 false true
    0
    0
    0
    0
    r00001t0 r00001t1 r00001t2 r00001t3
private theorem r00010t0 : directMatrix 16 2 0 0 0 true true false 0 =
    0 := by decide +kernel
private theorem r00010t1 : directMatrix 16 2 0 0 0 true true false 1 =
    0 := by decide +kernel
private theorem r00010t2 : directMatrix 16 2 0 0 0 true true false 2 =
    0 := by decide +kernel
private theorem r00010t3 : directMatrix 16 2 0 0 0 true true false 3 =
    0 := by decide +kernel
private def r00010 : Line 0 0 0 true false :=
  line 0 0 0 true false
    0
    0
    0
    0
    r00010t0 r00010t1 r00010t2 r00010t3
private theorem r00011t0 : directMatrix 16 2 0 0 0 true true true 0 =
    0 := by decide +kernel
private theorem r00011t1 : directMatrix 16 2 0 0 0 true true true 1 =
    0 := by decide +kernel
private theorem r00011t2 : directMatrix 16 2 0 0 0 true true true 2 =
    0 := by decide +kernel
private theorem r00011t3 : directMatrix 16 2 0 0 0 true true true 3 =
    0 := by decide +kernel
private def r00011 : Line 0 0 0 true true :=
  line 0 0 0 true true
    0
    0
    0
    0
    r00011t0 r00011t1 r00011t2 r00011t3
private def r000 : ∀ i h, Line 0 0 0 i h
  | false, false => r00000
  | false, true => r00001
  | true, false => r00010
  | true, true => r00011

def insert (b : Book) : Book :=
  let b := put b 0 0 0 r000
  b

end RetainPacked2752.Lookup.Degree0From0To0
