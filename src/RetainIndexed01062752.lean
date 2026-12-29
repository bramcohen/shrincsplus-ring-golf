import RetainIndexed2752
namespace RetainPacked2752.Projected.Indexed
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

private theorem b010_0_1 : sample 0 1 0 0 1 = ((23277312,130824475709184),(23277312,130824475709184)) := by decide +kernel
private theorem b010_0_2 : sample 0 1 0 0 2 = ((0,0),(0,0)) := by decide +kernel
private theorem b010_0_3 : sample 0 1 0 0 3 = ((142963872,6795711169848480),(142963872,6795711169848480)) := by decide +kernel
private theorem b010_0_4 : sample 0 1 0 0 4 = ((0,0),(0,0)) := by decide +kernel
private theorem b010_0_5 : sample 0 1 0 0 5 = ((32168800,390416029992800),(32168800,390416029992800)) := by decide +kernel
private theorem b010_0_6 : sample 0 1 0 0 6 = ((0,0),(0,0)) := by decide +kernel
private theorem b010_0_7 : sample 0 1 0 0 7 = ((115136480,5504083882975200),(115136480,5504083882975200)) := by decide +kernel
private theorem b010_0_8 : sample 0 1 0 0 8 = ((0,0),(0,0)) := by decide +kernel
private theorem b010_0_9 : sample 0 1 0 0 9 = ((87415552,1052203603729152),(87415552,1052203603729152)) := by decide +kernel
private theorem b010_0_10 : sample 0 1 0 0 10 = ((0,0),(0,0)) := by decide +kernel
private theorem b010_0_11 : sample 0 1 0 0 11 = ((373416992,17884786293905440),(373416992,17884786293905440)) := by decide +kernel
private theorem b010_0_12 : sample 0 1 0 0 12 = ((0,0),(0,0)) := by decide +kernel
private theorem b010_0_13 : sample 0 1 0 0 13 = ((809697440,6393242244347040),(1412727456,11154671368910496)) := by decide +kernel
private theorem b010_0_14 : sample 0 1 0 0 14 = ((534534400,534534400),(1137622272,1137622272)) := by decide +kernel
private theorem b010_0_15 : sample 0 1 0 0 15 = ((19526752,381294063196256),(951546464,18580612770551392)) := by decide +kernel

def b010 : Book 0 1 0 :=
  let b := empty 0 1 0
  let b := put b 0 1 _ b010_0_1
  let b := put b 0 2 _ b010_0_2
  let b := put b 0 3 _ b010_0_3
  let b := put b 0 4 _ b010_0_4
  let b := put b 0 5 _ b010_0_5
  let b := put b 0 6 _ b010_0_6
  let b := put b 0 7 _ b010_0_7
  let b := put b 0 8 _ b010_0_8
  let b := put b 0 9 _ b010_0_9
  let b := put b 0 10 _ b010_0_10
  let b := put b 0 11 _ b010_0_11
  let b := put b 0 12 _ b010_0_12
  let b := put b 0 13 _ b010_0_13
  let b := put b 0 14 _ b010_0_14
  let b := put b 0 15 _ b010_0_15
  b

end RetainPacked2752.Projected.Indexed
