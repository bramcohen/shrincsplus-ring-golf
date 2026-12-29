import RetainIndexed2752
namespace RetainPacked2752.Projected.Indexed
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

private theorem b000_0_1 : sample 0 0 0 0 1 = ((0,0),(0,0)) := by decide +kernel
private theorem b000_0_2 : sample 0 0 0 0 2 = ((0,0),(0,0)) := by decide +kernel
private theorem b000_0_3 : sample 0 0 0 0 3 = ((0,0),(0,0)) := by decide +kernel
private theorem b000_0_4 : sample 0 0 0 0 4 = ((0,0),(0,0)) := by decide +kernel
private theorem b000_0_5 : sample 0 0 0 0 5 = ((0,0),(0,0)) := by decide +kernel
private theorem b000_0_6 : sample 0 0 0 0 6 = ((0,0),(0,0)) := by decide +kernel
private theorem b000_0_7 : sample 0 0 0 0 7 = ((0,0),(0,0)) := by decide +kernel
private theorem b000_0_8 : sample 0 0 0 0 8 = ((0,0),(0,0)) := by decide +kernel
private theorem b000_0_9 : sample 0 0 0 0 9 = ((0,0),(0,0)) := by decide +kernel
private theorem b000_0_10 : sample 0 0 0 0 10 = ((0,0),(0,0)) := by decide +kernel
private theorem b000_0_11 : sample 0 0 0 0 11 = ((0,0),(0,0)) := by decide +kernel
private theorem b000_0_12 : sample 0 0 0 0 12 = ((0,0),(0,0)) := by decide +kernel
private theorem b000_0_13 : sample 0 0 0 0 13 = ((0,0),(0,0)) := by decide +kernel
private theorem b000_0_14 : sample 0 0 0 0 14 = ((0,0),(0,0)) := by decide +kernel
private theorem b000_0_15 : sample 0 0 0 0 15 = ((23120,23120),(23120,23120)) := by decide +kernel

def b000 : Book 0 0 0 :=
  let b := empty 0 0 0
  let b := put b 0 1 _ b000_0_1
  let b := put b 0 2 _ b000_0_2
  let b := put b 0 3 _ b000_0_3
  let b := put b 0 4 _ b000_0_4
  let b := put b 0 5 _ b000_0_5
  let b := put b 0 6 _ b000_0_6
  let b := put b 0 7 _ b000_0_7
  let b := put b 0 8 _ b000_0_8
  let b := put b 0 9 _ b000_0_9
  let b := put b 0 10 _ b000_0_10
  let b := put b 0 11 _ b000_0_11
  let b := put b 0 12 _ b000_0_12
  let b := put b 0 13 _ b000_0_13
  let b := put b 0 14 _ b000_0_14
  let b := put b 0 15 _ b000_0_15
  b

end RetainPacked2752.Projected.Indexed
