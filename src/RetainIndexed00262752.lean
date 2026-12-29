import RetainIndexed2752
namespace RetainPacked2752.Projected.Indexed
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

private theorem b002_0_1 : sample 0 0 2 0 1 = ((0,0),(0,0)) := by decide +kernel
private theorem b002_0_2 : sample 0 0 2 0 2 = ((0,0),(0,0)) := by decide +kernel
private theorem b002_0_3 : sample 0 0 2 0 3 = ((44048055316480,307136048305072083198586880),(149396003737600,2106117721851475535626752000)) := by decide +kernel
private theorem b002_0_4 : sample 0 0 2 0 4 = ((0,0),(0,0)) := by decide +kernel
private theorem b002_0_5 : sample 0 0 2 0 5 = ((0,0),(0,0)) := by decide +kernel
private theorem b002_0_6 : sample 0 0 2 0 6 = ((0,0),(0,0)) := by decide +kernel
private theorem b002_0_7 : sample 0 0 2 0 7 = ((92610763699200,78831731367318811650301529474905414579200),(314319348864000,908072170518286023566316813299656729728000)) := by decide +kernel
private theorem b002_0_8 : sample 0 0 2 0 8 = ((0,0),(0,0)) := by decide +kernel
private theorem b002_0_9 : sample 0 0 2 0 9 = ((0,0),(0,0)) := by decide +kernel
private theorem b002_0_10 : sample 0 0 2 0 10 = ((0,0),(0,0)) := by decide +kernel
private theorem b002_0_11 : sample 0 0 2 0 11 = ((42460991979520,1278184416543279608608849920),(210902260047872,13668723136653587283140337664)) := by decide +kernel
private theorem b002_0_12 : sample 0 0 2 0 12 = ((0,0),(0,0)) := by decide +kernel
private theorem b002_0_13 : sample 0 0 2 0 13 = ((0,0),(0,0)) := by decide +kernel
private theorem b002_0_14 : sample 0 0 2 0 14 = ((0,0),(0,0)) := by decide +kernel
private theorem b002_0_15 : sample 0 0 2 0 15 = ((18615154252800,6450597113923840372876791872449721932800),(116322248342528,251879147701756169125367071518760551234560)) := by decide +kernel
private theorem b002_4_6 : sample 0 0 2 4 6 = ((0,0),(0,0)) := by decide +kernel
private theorem b002_4_10 : sample 0 0 2 4 10 = ((0,0),(0,0)) := by decide +kernel
private theorem b002_4_14 : sample 0 0 2 4 14 = ((0,0),(0,0)) := by decide +kernel
private theorem b002_8_12 : sample 0 0 2 8 12 = ((0,0),(0,0)) := by decide +kernel

def b002 : Book 0 0 2 :=
  let b := empty 0 0 2
  let b := put b 0 1 _ b002_0_1
  let b := put b 0 2 _ b002_0_2
  let b := put b 0 3 _ b002_0_3
  let b := put b 0 4 _ b002_0_4
  let b := put b 0 5 _ b002_0_5
  let b := put b 0 6 _ b002_0_6
  let b := put b 0 7 _ b002_0_7
  let b := put b 0 8 _ b002_0_8
  let b := put b 0 9 _ b002_0_9
  let b := put b 0 10 _ b002_0_10
  let b := put b 0 11 _ b002_0_11
  let b := put b 0 12 _ b002_0_12
  let b := put b 0 13 _ b002_0_13
  let b := put b 0 14 _ b002_0_14
  let b := put b 0 15 _ b002_0_15
  let b := put b 4 6 _ b002_4_6
  let b := put b 4 10 _ b002_4_10
  let b := put b 4 14 _ b002_4_14
  let b := put b 8 12 _ b002_8_12
  b

end RetainPacked2752.Projected.Indexed
