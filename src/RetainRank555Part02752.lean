import RetainRankTable2752

namespace RetainPacked2752.Lookup.Degree5From5To5.Part0
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

private theorem r00500t0 : directMatrix 16 2 0 0 5 false true false 0 =
    0 := by decide +kernel
private theorem r00500t1 : directMatrix 16 2 0 0 5 false true false 1 =
    0 := by decide +kernel
private theorem r00500t2 : directMatrix 16 2 0 0 5 false true false 2 =
    0 := by decide +kernel
private theorem r00500t3 : directMatrix 16 2 0 0 5 false true false 3 =
    0 := by decide +kernel
private def r00500 : Line 0 0 5 false false :=
  line 0 0 5 false false
    0
    0
    0
    0
    r00500t0 r00500t1 r00500t2 r00500t3
private theorem r00501t0 : directMatrix 16 2 0 0 5 false true true 0 =
    0 := by decide +kernel
private theorem r00501t1 : directMatrix 16 2 0 0 5 false true true 1 =
    0 := by decide +kernel
private theorem r00501t2 : directMatrix 16 2 0 0 5 false true true 2 =
    0 := by decide +kernel
private theorem r00501t3 : directMatrix 16 2 0 0 5 false true true 3 =
    0 := by decide +kernel
private def r00501 : Line 0 0 5 false true :=
  line 0 0 5 false true
    0
    0
    0
    0
    r00501t0 r00501t1 r00501t2 r00501t3
private theorem r00510t0 : directMatrix 16 2 0 0 5 true true false 0 =
    0 := by decide +kernel
private theorem r00510t1 : directMatrix 16 2 0 0 5 true true false 1 =
    0 := by decide +kernel
private theorem r00510t2 : directMatrix 16 2 0 0 5 true true false 2 =
    0 := by decide +kernel
private theorem r00510t3 : directMatrix 16 2 0 0 5 true true false 3 =
    0 := by decide +kernel
private def r00510 : Line 0 0 5 true false :=
  line 0 0 5 true false
    0
    0
    0
    0
    r00510t0 r00510t1 r00510t2 r00510t3
private theorem r00511t0 : directMatrix 16 2 0 0 5 true true true 0 =
    0 := by decide +kernel
private theorem r00511t1 : directMatrix 16 2 0 0 5 true true true 1 =
    0 := by decide +kernel
private theorem r00511t2 : directMatrix 16 2 0 0 5 true true true 2 =
    0 := by decide +kernel
private theorem r00511t3 : directMatrix 16 2 0 0 5 true true true 3 =
    0 := by decide +kernel
private def r00511 : Line 0 0 5 true true :=
  line 0 0 5 true true
    0
    0
    0
    0
    r00511t0 r00511t1 r00511t2 r00511t3
private def r005 : ∀ i h, Line 0 0 5 i h
  | false, false => r00500
  | false, true => r00501
  | true, false => r00510
  | true, true => r00511

def insert (b : Book) : Book :=
  let b := put b 0 0 5 r005
  b

end RetainPacked2752.Lookup.Degree5From5To5.Part0
