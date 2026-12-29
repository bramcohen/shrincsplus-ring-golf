import RetainFirstRank2752

namespace RetainPacked2752.First64
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

private theorem entry0130t0 :
    directMatrix 64 1 0 1 3 false false false 0 =
      0 := by decide +kernel

private theorem entry0130t1 :
    directMatrix 64 1 0 1 3 false false false 1 =
      0 := by decide +kernel

private theorem entry0130t2 :
    directMatrix 64 1 0 1 3 false false false 2 =
      0 := by decide +kernel

private theorem entry0130t3 :
    directMatrix 64 1 0 1 3 false false false 3 =
      0 := by decide +kernel

private def entry0130 : Line 0 1 3 false :=
  line 0 1 3 false 0 0 0 0
    entry0130t0 entry0130t1 entry0130t2 entry0130t3

private theorem entry0131t0 :
    directMatrix 64 1 0 1 3 false false true 0 =
      0 := by decide +kernel

private theorem entry0131t1 :
    directMatrix 64 1 0 1 3 false false true 1 =
      0 := by decide +kernel

private theorem entry0131t2 :
    directMatrix 64 1 0 1 3 false false true 2 =
      0 := by decide +kernel

private theorem entry0131t3 :
    directMatrix 64 1 0 1 3 false false true 3 =
      0 := by decide +kernel

private def entry0131 : Line 0 1 3 true :=
  line 0 1 3 true 0 0 0 0
    entry0131t0 entry0131t1 entry0131t2 entry0131t3

def entry013 : (h : Bool) → Line 0 1 3 h
  | false => entry0130
  | true => entry0131

end RetainPacked2752.First64
