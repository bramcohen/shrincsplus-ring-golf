import RetainIndexed2752
namespace RetainPacked2752.Projected.Indexed
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

private theorem b004_0_1 : sample 0 0 4 0 1 = ((0,0),(0,0)) := by decide +kernel
private theorem b004_0_2 : sample 0 0 4 0 2 = ((0,0),(0,0)) := by decide +kernel
private theorem b004_0_3 : sample 0 0 4 0 3 = ((1007598875487793693327360,40119674501038784585226946924618390084688008396554068417827293737544889139343209652367822684160),(14398704679699510507601920,238233820529808673777172558985029404126718334801279542359979262171771123861512530543067558770114560)) := by decide +kernel
private theorem b004_0_4 : sample 0 0 4 0 4 = ((0,0),(0,0)) := by decide +kernel
private theorem b004_0_5 : sample 0 0 4 0 5 = ((0,0),(0,0)) := by decide +kernel
private theorem b004_0_6 : sample 0 0 4 0 6 = ((0,0),(0,0)) := by decide +kernel
private theorem b004_0_7 : sample 0 0 4 0 7 = ((519185289046463297421312,1274547756251829606747900484735673761569542505713353722191276896059684825906128803177299643927139758337139468372344832),(7628142379992033781678080,59393888820745227731019553827627424694757641567171823845534205768511284799982545346376365605105129572762812314981429739520)) := by decide +kernel
private theorem b004_0_8 : sample 0 0 4 0 8 = ((0,0),(0,0)) := by decide +kernel
private theorem b004_0_9 : sample 0 0 4 0 9 = ((0,0),(0,0)) := by decide +kernel
private theorem b004_0_10 : sample 0 0 4 0 10 = ((0,0),(0,0)) := by decide +kernel
private theorem b004_0_11 : sample 0 0 4 0 11 = ((148452666785680866672640,163458134425332928942638224107729713345572999578011060783006138925125243242509486134200893440),(4298302567227253267103744,8735474545659083978560270311421056182854116619346502790666341813352753272765424751915898555596800)) := by decide +kernel
private theorem b004_0_12 : sample 0 0 4 0 12 = ((0,0),(0,0)) := by decide +kernel
private theorem b004_0_13 : sample 0 0 4 0 13 = ((0,0),(0,0)) := by decide +kernel
private theorem b004_0_14 : sample 0 0 4 0 14 = ((0,0),(0,0)) := by decide +kernel
private theorem b004_0_15 : sample 0 0 4 0 15 = ((15901424805830641778688,1016670446934759163749327203316656952946829667535406726794616821235749654399234209897865067220603442466488516608),(733062471093498430816256,4591979979346156777523477285313296500976225743779300371015148114556326830983957552255689784120005343234596914466848768)) := by decide +kernel
private theorem b004_4_6 : sample 0 0 4 4 6 = ((0,0),(0,0)) := by decide +kernel
private theorem b004_4_10 : sample 0 0 4 4 10 = ((0,0),(0,0)) := by decide +kernel
private theorem b004_4_14 : sample 0 0 4 4 14 = ((0,0),(0,0)) := by decide +kernel
private theorem b004_8_12 : sample 0 0 4 8 12 = ((0,0),(0,0)) := by decide +kernel
private theorem b004_12_14 : sample 0 0 4 12 14 = ((0,0),(0,0)) := by decide +kernel

def b004 : Book 0 0 4 :=
  let b := empty 0 0 4
  let b := put b 0 1 _ b004_0_1
  let b := put b 0 2 _ b004_0_2
  let b := put b 0 3 _ b004_0_3
  let b := put b 0 4 _ b004_0_4
  let b := put b 0 5 _ b004_0_5
  let b := put b 0 6 _ b004_0_6
  let b := put b 0 7 _ b004_0_7
  let b := put b 0 8 _ b004_0_8
  let b := put b 0 9 _ b004_0_9
  let b := put b 0 10 _ b004_0_10
  let b := put b 0 11 _ b004_0_11
  let b := put b 0 12 _ b004_0_12
  let b := put b 0 13 _ b004_0_13
  let b := put b 0 14 _ b004_0_14
  let b := put b 0 15 _ b004_0_15
  let b := put b 4 6 _ b004_4_6
  let b := put b 4 10 _ b004_4_10
  let b := put b 4 14 _ b004_4_14
  let b := put b 8 12 _ b004_8_12
  let b := put b 12 14 _ b004_12_14
  b

end RetainPacked2752.Projected.Indexed
