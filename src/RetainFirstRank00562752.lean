import RetainFirstRank2752

namespace RetainPacked2752.First64
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

private theorem entry0050t0 :
    directMatrix 64 1 0 0 5 false false false 0 =
      0 := by decide +kernel

private theorem entry0050t1 :
    directMatrix 64 1 0 0 5 false false false 1 =
      0 := by decide +kernel

private theorem entry0050t2 :
    directMatrix 64 1 0 0 5 false false false 2 =
      0 := by decide +kernel

private theorem entry0050t3 :
    directMatrix 64 1 0 0 5 false false false 3 =
      0 := by decide +kernel

private def entry0050 : Line 0 0 5 false :=
  line 0 0 5 false 0 0 0 0
    entry0050t0 entry0050t1 entry0050t2 entry0050t3

private theorem entry0051t0 :
    directMatrix 64 1 0 0 5 false false true 0 =
      0 := by decide +kernel

private theorem entry0051t1 :
    directMatrix 64 1 0 0 5 false false true 1 =
      0 := by decide +kernel

private theorem entry0051t2 :
    directMatrix 64 1 0 0 5 false false true 2 =
      0 := by decide +kernel

private theorem entry0051t3 :
    directMatrix 64 1 0 0 5 false false true 3 =
      0 := by decide +kernel

private def entry0051 : Line 0 0 5 true :=
  line 0 0 5 true 0 0 0 0
    entry0051t0 entry0051t1 entry0051t2 entry0051t3

def entry005 : (h : Bool) → Line 0 0 5 h
  | false => entry0050
  | true => entry0051

end RetainPacked2752.First64
