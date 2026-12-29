import RetainIndexed00462752

namespace RetainPacked2752.Selection
open RetainBatch2752
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def selected004_0 : Batch Key := [
  ((0,0,3,0),30921170648225083163672576),
  ((0,0,7,0),10427955643068878594506752),
  ((0,0,11,0),6360676284559965542154240),
  ((0,0,15,0),490940728136970568466432),
  ((0,1,3,0),23938758640409561826066432),
  ((0,1,7,0),13477919114258926257831936),
  ((0,1,11,0),7526499407253000010334208),
  ((0,1,15,0),1074280229375790676967424),
  ((0,2,3,0),6289187469271424198246400),
  ((0,2,7,0),6826372327649226683056128),
  ((0,2,11,0),3259993090755794357452800),
  ((0,2,15,0),925584193547725462044672),
  ((0,3,3,0),476097462843147615731712),
  ((0,3,7,0),1716731632697454945632256),
  ((0,3,11,0),639852153482976625164288),
  ((0,3,15,0),377839034090184448671744),
  ((0,4,7,0),140331958479501835370496),
  ((0,4,15,0),127211398446645134229504)
]

theorem selected004_0_eq :
    entries 16 6 0 0 4 false false = selected004_0 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b004]
  decide +kernel

def selected004_1 : Batch Key := [
]

theorem selected004_1_eq :
    entries 16 6 0 0 4 true false = selected004_1 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b004]
  decide +kernel

def selected004_2 : Batch Key := [
]

theorem selected004_2_eq :
    entries 16 6 0 0 4 false true = selected004_2 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b004]
  decide +kernel

end RetainPacked2752.Selection
