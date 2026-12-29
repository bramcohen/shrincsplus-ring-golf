import RetainFirstRank2752

namespace RetainPacked2752.First64
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

private theorem entry0040t0 :
    directMatrix 64 1 0 0 4 false false false 0 =
      0 := by decide +kernel

private theorem entry0040t1 :
    directMatrix 64 1 0 0 4 false false false 1 =
      0 := by decide +kernel

private theorem entry0040t2 :
    directMatrix 64 1 0 0 4 false false false 2 =
      0 := by decide +kernel

private theorem entry0040t3 :
    directMatrix 64 1 0 0 4 false false false 3 =
      0 := by decide +kernel

private def entry0040 : Line 0 0 4 false :=
  line 0 0 4 false 0 0 0 0
    entry0040t0 entry0040t1 entry0040t2 entry0040t3

private theorem entry0041t0 :
    directMatrix 64 1 0 0 4 false false true 0 =
      0 := by decide +kernel

private theorem entry0041t1 :
    directMatrix 64 1 0 0 4 false false true 1 =
      0 := by decide +kernel

private theorem entry0041t2 :
    directMatrix 64 1 0 0 4 false false true 2 =
      0 := by decide +kernel

private theorem entry0041t3 :
    directMatrix 64 1 0 0 4 false false true 3 =
      0 := by decide +kernel

private def entry0041 : Line 0 0 4 true :=
  line 0 0 4 true 0 0 0 0
    entry0041t0 entry0041t1 entry0041t2 entry0041t3

def entry004 : (h : Bool) → Line 0 0 4 h
  | false => entry0040
  | true => entry0041

end RetainPacked2752.First64
