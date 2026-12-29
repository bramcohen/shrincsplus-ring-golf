import RetainIndexed2752
namespace RetainPacked2752.Projected.Indexed
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

private theorem b100_0_1 : sample 1 0 0 0 1 = ((8751680,23807098835520),(8751680,23807098835520)) := by decide +kernel
private theorem b100_0_2 : sample 1 0 0 0 2 = ((8788736,23942494329600),(8788736,23942494329600)) := by decide +kernel
private theorem b100_0_3 : sample 1 0 0 0 3 = ((7279472,24202562841968),(7279472,24202562841968)) := by decide +kernel
private theorem b100_0_4 : sample 1 0 0 0 4 = ((8793920,24055952832320),(8793920,24055952832320)) := by decide +kernel
private theorem b100_0_5 : sample 1 0 0 0 5 = ((7290480,24297135796080),(7290480,24297135796080)) := by decide +kernel
private theorem b100_0_6 : sample 1 0 0 0 6 = ((7230384,23888733221808),(7230384,23888733221808)) := by decide +kernel
private theorem b100_0_7 : sample 1 0 0 0 7 = ((1236096,763967896704),(1236096,763967896704)) := by decide +kernel
private theorem b100_0_8 : sample 1 0 0 0 8 = ((20418368,55278586431296),(20418368,55278586431296)) := by decide +kernel
private theorem b100_0_9 : sample 1 0 0 0 9 = ((23289408,77113675275840),(23289408,77113675275840)) := by decide +kernel
private theorem b100_0_10 : sample 1 0 0 0 10 = ((23322208,77902914838112),(23322208,77902914838112)) := by decide +kernel
private theorem b100_0_11 : sample 1 0 0 0 11 = ((9775440,6157911347280),(9775440,6157911347280)) := by decide +kernel
private theorem b100_0_12 : sample 1 0 0 0 12 = ((78708864,261540188717184),(78708864,261540188717184)) := by decide +kernel
private theorem b100_0_13 : sample 1 0 0 0 13 = ((58872656,36797823778896),(58872656,36797823778896)) := by decide +kernel
private theorem b100_0_14 : sample 1 0 0 0 14 = ((267889712,166764828286256),(267889712,166764828286256)) := by decide +kernel
private theorem b100_0_15 : sample 1 0 0 0 15 = ((0,0),(0,0)) := by decide +kernel

def b100 : Book 1 0 0 :=
  let b := empty 1 0 0
  let b := put b 0 1 _ b100_0_1
  let b := put b 0 2 _ b100_0_2
  let b := put b 0 3 _ b100_0_3
  let b := put b 0 4 _ b100_0_4
  let b := put b 0 5 _ b100_0_5
  let b := put b 0 6 _ b100_0_6
  let b := put b 0 7 _ b100_0_7
  let b := put b 0 8 _ b100_0_8
  let b := put b 0 9 _ b100_0_9
  let b := put b 0 10 _ b100_0_10
  let b := put b 0 11 _ b100_0_11
  let b := put b 0 12 _ b100_0_12
  let b := put b 0 13 _ b100_0_13
  let b := put b 0 14 _ b100_0_14
  let b := put b 0 15 _ b100_0_15
  b

end RetainPacked2752.Projected.Indexed
