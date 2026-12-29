import RetainFirstRank2752

namespace RetainPacked2752.First64
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

private theorem entry0140t0 :
    directMatrix 64 1 0 1 4 false false false 0 =
      0 := by decide +kernel

private theorem entry0140t1 :
    directMatrix 64 1 0 1 4 false false false 1 =
      0 := by decide +kernel

private theorem entry0140t2 :
    directMatrix 64 1 0 1 4 false false false 2 =
      0 := by decide +kernel

private theorem entry0140t3 :
    directMatrix 64 1 0 1 4 false false false 3 =
      0 := by decide +kernel

private def entry0140 : Line 0 1 4 false :=
  line 0 1 4 false 0 0 0 0
    entry0140t0 entry0140t1 entry0140t2 entry0140t3

private theorem entry0141t0 :
    directMatrix 64 1 0 1 4 false false true 0 =
      0 := by decide +kernel

private theorem entry0141t1 :
    directMatrix 64 1 0 1 4 false false true 1 =
      0 := by decide +kernel

private theorem entry0141t2 :
    directMatrix 64 1 0 1 4 false false true 2 =
      0 := by decide +kernel

private theorem entry0141t3 :
    directMatrix 64 1 0 1 4 false false true 3 =
      0 := by decide +kernel

private def entry0141 : Line 0 1 4 true :=
  line 0 1 4 true 0 0 0 0
    entry0141t0 entry0141t1 entry0141t2 entry0141t3

def entry014 : (h : Bool) → Line 0 1 4 h
  | false => entry0140
  | true => entry0141

end RetainPacked2752.First64
