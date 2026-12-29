import RetainIndexed2752
namespace RetainPacked2752.Projected.Indexed
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

private theorem b003_0_1 : sample 0 0 3 0 1 = ((0,0),(0,0)) := by decide +kernel
private theorem b003_0_2 : sample 0 0 3 0 2 = ((0,0),(0,0)) := by decide +kernel
private theorem b003_0_3 : sample 0 0 3 0 3 = ((7951069128552038400,40303083751592465121259772945259347227072442165751398400),(55433054238565908480,3973851187474371240673995340593473902157541770208031457280)) := by decide +kernel
private theorem b003_0_4 : sample 0 0 3 0 4 = ((0,0),(0,0)) := by decide +kernel
private theorem b003_0_5 : sample 0 0 3 0 5 = ((0,0),(0,0)) := by decide +kernel
private theorem b003_0_6 : sample 0 0 3 0 6 = ((0,0),(0,0)) := by decide +kernel
private theorem b003_0_7 : sample 0 0 3 0 7 = ((7174379755658616832,156602842498015979036598846744307298693943668122129613331570214153400950784),(50672564439766507520,55177905147380522470700082757816947631810485772475622487315930100447152414720)) := by decide +kernel
private theorem b003_0_8 : sample 0 0 3 0 8 = ((0,0),(0,0)) := by decide +kernel
private theorem b003_0_9 : sample 0 0 3 0 9 = ((0,0),(0,0)) := by decide +kernel
private theorem b003_0_10 : sample 0 0 3 0 10 = ((0,0),(0,0)) := by decide +kernel
private theorem b003_0_11 : sample 0 0 3 0 11 = ((2620830788432281600,8868571828549259708958876228841071550212532989407641600),(31153833360120496128,2728813283182883530648863436811915935539593947686160711680)) := by decide +kernel
private theorem b003_0_12 : sample 0 0 3 0 12 = ((0,0),(0,0)) := by decide +kernel
private theorem b003_0_13 : sample 0 0 3 0 13 = ((0,0),(0,0)) := by decide +kernel
private theorem b003_0_14 : sample 0 0 3 0 14 = ((0,0),(0,0)) := by decide +kernel
private theorem b003_0_15 : sample 0 0 3 0 15 = ((540249913492103168,85188078820536995913056206160522809418103769391560566566297609837862912),(9032784650627407872,398161877129135412048005177376262464863748265015493985017242143572994514944)) := by decide +kernel
private theorem b003_4_6 : sample 0 0 3 4 6 = ((0,0),(0,0)) := by decide +kernel
private theorem b003_4_10 : sample 0 0 3 4 10 = ((0,0),(0,0)) := by decide +kernel
private theorem b003_4_14 : sample 0 0 3 4 14 = ((0,0),(0,0)) := by decide +kernel
private theorem b003_8_12 : sample 0 0 3 8 12 = ((0,0),(0,0)) := by decide +kernel

def b003 : Book 0 0 3 :=
  let b := empty 0 0 3
  let b := put b 0 1 _ b003_0_1
  let b := put b 0 2 _ b003_0_2
  let b := put b 0 3 _ b003_0_3
  let b := put b 0 4 _ b003_0_4
  let b := put b 0 5 _ b003_0_5
  let b := put b 0 6 _ b003_0_6
  let b := put b 0 7 _ b003_0_7
  let b := put b 0 8 _ b003_0_8
  let b := put b 0 9 _ b003_0_9
  let b := put b 0 10 _ b003_0_10
  let b := put b 0 11 _ b003_0_11
  let b := put b 0 12 _ b003_0_12
  let b := put b 0 13 _ b003_0_13
  let b := put b 0 14 _ b003_0_14
  let b := put b 0 15 _ b003_0_15
  let b := put b 4 6 _ b003_4_6
  let b := put b 4 10 _ b003_4_10
  let b := put b 4 14 _ b003_4_14
  let b := put b 8 12 _ b003_8_12
  b

end RetainPacked2752.Projected.Indexed
