import Uniform2754LateWeightedQuick
import Uniform2754LateWeightedMoments8

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

def cost8_0_0 : Tree :=
  buildTree (eval% ((costKeys 0 0).map fun ms => (ms, quickPrice moments8 32 true ms)))

theorem cost8_0_0_ok : cost8_0_0.check (testPrice moments8 32 true) = true := by decide +kernel

def costs8_0 : Tree := cost8_0_0

theorem costs8_0_ok : costs8_0.check (testPrice moments8 32 true) = true :=
  cost8_0_0_ok

def cost8_1_0 : Tree :=
  buildTree (eval% ((costKeys 1 0).map fun ms => (ms, quickPrice moments8 33 true ms)))

theorem cost8_1_0_ok : cost8_1_0.check (testPrice moments8 33 true) = true := by decide +kernel

def costs8_1 : Tree := cost8_1_0

theorem costs8_1_ok : costs8_1.check (testPrice moments8 33 true) = true :=
  cost8_1_0_ok

def cost8_2_0 : Tree :=
  buildTree (eval% ((costKeys 2 0).map fun ms => (ms, quickPrice moments8 34 true ms)))

theorem cost8_2_0_ok : cost8_2_0.check (testPrice moments8 34 true) = true := by decide +kernel

def cost8_2_1 : Tree :=
  buildTree (eval% ((costKeys 2 1).map fun ms => (ms, quickPrice moments8 34 true ms)))

theorem cost8_2_1_ok : cost8_2_1.check (testPrice moments8 34 true) = true := by decide +kernel

def costs8_2 : Tree := (.fork 5735 cost8_2_0 cost8_2_1)

theorem costs8_2_ok : costs8_2.check (testPrice moments8 34 true) = true :=
  (Bool.and_eq_true _ _ |>.mpr ⟨cost8_2_0_ok,cost8_2_1_ok⟩)

def cost8_3_0 : Tree :=
  buildTree (eval% ((costKeys 3 0).map fun ms => (ms, quickPrice moments8 35 true ms)))

theorem cost8_3_0_ok : cost8_3_0.check (testPrice moments8 35 true) = true := by decide +kernel

def cost8_3_1 : Tree :=
  buildTree (eval% ((costKeys 3 1).map fun ms => (ms, quickPrice moments8 35 true ms)))

theorem cost8_3_1_ok : cost8_3_1.check (testPrice moments8 35 true) = true := by decide +kernel

def cost8_3_2 : Tree :=
  buildTree (eval% ((costKeys 3 2).map fun ms => (ms, quickPrice moments8 35 true ms)))

theorem cost8_3_2_ok : cost8_3_2.check (testPrice moments8 35 true) = true := by decide +kernel

def cost8_3_3 : Tree :=
  buildTree (eval% ((costKeys 3 3).map fun ms => (ms, quickPrice moments8 35 true ms)))

theorem cost8_3_3_ok : cost8_3_3.check (testPrice moments8 35 true) = true := by decide +kernel

def cost8_3_4 : Tree :=
  buildTree (eval% ((costKeys 3 4).map fun ms => (ms, quickPrice moments8 35 true ms)))

theorem cost8_3_4_ok : cost8_3_4.check (testPrice moments8 35 true) = true := by decide +kernel

def cost8_3_5 : Tree :=
  buildTree (eval% ((costKeys 3 5).map fun ms => (ms, quickPrice moments8 35 true ms)))

theorem cost8_3_5_ok : cost8_3_5.check (testPrice moments8 35 true) = true := by decide +kernel

def cost8_3_6 : Tree :=
  buildTree (eval% ((costKeys 3 6).map fun ms => (ms, quickPrice moments8 35 true ms)))

theorem cost8_3_6_ok : cost8_3_6.check (testPrice moments8 35 true) = true := by decide +kernel

def cost8_3_7 : Tree :=
  buildTree (eval% ((costKeys 3 7).map fun ms => (ms, quickPrice moments8 35 true ms)))

theorem cost8_3_7_ok : cost8_3_7.check (testPrice moments8 35 true) = true := by decide +kernel

def cost8_3_8 : Tree :=
  buildTree (eval% ((costKeys 3 8).map fun ms => (ms, quickPrice moments8 35 true ms)))

theorem cost8_3_8_ok : cost8_3_8.check (testPrice moments8 35 true) = true := by decide +kernel

def cost8_3_9 : Tree :=
  buildTree (eval% ((costKeys 3 9).map fun ms => (ms, quickPrice moments8 35 true ms)))

theorem cost8_3_9_ok : cost8_3_9.check (testPrice moments8 35 true) = true := by decide +kernel

def cost8_3_10 : Tree :=
  buildTree (eval% ((costKeys 3 10).map fun ms => (ms, quickPrice moments8 35 true ms)))

theorem cost8_3_10_ok : cost8_3_10.check (testPrice moments8 35 true) = true := by decide +kernel

def cost8_3_11 : Tree :=
  buildTree (eval% ((costKeys 3 11).map fun ms => (ms, quickPrice moments8 35 true ms)))

theorem cost8_3_11_ok : cost8_3_11.check (testPrice moments8 35 true) = true := by decide +kernel

def cost8_3_12 : Tree :=
  buildTree (eval% ((costKeys 3 12).map fun ms => (ms, quickPrice moments8 35 true ms)))

theorem cost8_3_12_ok : cost8_3_12.check (testPrice moments8 35 true) = true := by decide +kernel

def costs8_3 : Tree := (.fork 74300 (.fork 5206 (.fork 397 cost8_3_0 (.fork 4573 cost8_3_1 cost8_3_2)) (.fork 7373 cost8_3_3 (.fork 70284 cost8_3_4 cost8_3_5))) (.fork 1123416 (.fork 78652 cost8_3_6 (.fork 1118538 cost8_3_7 cost8_3_8)) (.fork 17901724 (.fork 1194124 cost8_3_9 cost8_3_10) (.fork 286410888 cost8_3_11 cost8_3_12))))

theorem costs8_3_ok : costs8_3.check (testPrice moments8 35 true) = true :=
  (Bool.and_eq_true _ _ |>.mpr ⟨(Bool.and_eq_true _ _ |>.mpr ⟨(Bool.and_eq_true _ _ |>.mpr ⟨cost8_3_0_ok,(Bool.and_eq_true _ _ |>.mpr ⟨cost8_3_1_ok,cost8_3_2_ok⟩)⟩),(Bool.and_eq_true _ _ |>.mpr ⟨cost8_3_3_ok,(Bool.and_eq_true _ _ |>.mpr ⟨cost8_3_4_ok,cost8_3_5_ok⟩)⟩)⟩),(Bool.and_eq_true _ _ |>.mpr ⟨(Bool.and_eq_true _ _ |>.mpr ⟨cost8_3_6_ok,(Bool.and_eq_true _ _ |>.mpr ⟨cost8_3_7_ok,cost8_3_8_ok⟩)⟩),(Bool.and_eq_true _ _ |>.mpr ⟨(Bool.and_eq_true _ _ |>.mpr ⟨cost8_3_9_ok,cost8_3_10_ok⟩),(Bool.and_eq_true _ _ |>.mpr ⟨cost8_3_11_ok,cost8_3_12_ok⟩)⟩)⟩)⟩)

def cost8_4_0 : Tree :=
  buildTree (eval% ((costKeys 4 0).map fun ms => (ms, quickPrice moments8 35 false ms)))

theorem cost8_4_0_ok : cost8_4_0.check (testPrice moments8 35 false) = true := by decide +kernel

def cost8_4_1 : Tree :=
  buildTree (eval% ((costKeys 4 1).map fun ms => (ms, quickPrice moments8 35 false ms)))

theorem cost8_4_1_ok : cost8_4_1.check (testPrice moments8 35 false) = true := by decide +kernel

def cost8_4_2 : Tree :=
  buildTree (eval% ((costKeys 4 2).map fun ms => (ms, quickPrice moments8 35 false ms)))

theorem cost8_4_2_ok : cost8_4_2.check (testPrice moments8 35 false) = true := by decide +kernel

def cost8_4_3 : Tree :=
  buildTree (eval% ((costKeys 4 3).map fun ms => (ms, quickPrice moments8 35 false ms)))

theorem cost8_4_3_ok : cost8_4_3.check (testPrice moments8 35 false) = true := by decide +kernel

def cost8_4_4 : Tree :=
  buildTree (eval% ((costKeys 4 4).map fun ms => (ms, quickPrice moments8 35 false ms)))

theorem cost8_4_4_ok : cost8_4_4.check (testPrice moments8 35 false) = true := by decide +kernel

def cost8_4_5 : Tree :=
  buildTree (eval% ((costKeys 4 5).map fun ms => (ms, quickPrice moments8 35 false ms)))

theorem cost8_4_5_ok : cost8_4_5.check (testPrice moments8 35 false) = true := by decide +kernel

def cost8_4_6 : Tree :=
  buildTree (eval% ((costKeys 4 6).map fun ms => (ms, quickPrice moments8 35 false ms)))

theorem cost8_4_6_ok : cost8_4_6.check (testPrice moments8 35 false) = true := by decide +kernel

def cost8_4_7 : Tree :=
  buildTree (eval% ((costKeys 4 7).map fun ms => (ms, quickPrice moments8 35 false ms)))

theorem cost8_4_7_ok : cost8_4_7.check (testPrice moments8 35 false) = true := by decide +kernel

def cost8_4_8 : Tree :=
  buildTree (eval% ((costKeys 4 8).map fun ms => (ms, quickPrice moments8 35 false ms)))

theorem cost8_4_8_ok : cost8_4_8.check (testPrice moments8 35 false) = true := by decide +kernel

def cost8_4_9 : Tree :=
  buildTree (eval% ((costKeys 4 9).map fun ms => (ms, quickPrice moments8 35 false ms)))

theorem cost8_4_9_ok : cost8_4_9.check (testPrice moments8 35 false) = true := by decide +kernel

def cost8_4_10 : Tree :=
  buildTree (eval% ((costKeys 4 10).map fun ms => (ms, quickPrice moments8 35 false ms)))

theorem cost8_4_10_ok : cost8_4_10.check (testPrice moments8 35 false) = true := by decide +kernel

def cost8_4_11 : Tree :=
  buildTree (eval% ((costKeys 4 11).map fun ms => (ms, quickPrice moments8 35 false ms)))

theorem cost8_4_11_ok : cost8_4_11.check (testPrice moments8 35 false) = true := by decide +kernel

def cost8_4_12 : Tree :=
  buildTree (eval% ((costKeys 4 12).map fun ms => (ms, quickPrice moments8 35 false ms)))

theorem cost8_4_12_ok : cost8_4_12.check (testPrice moments8 35 false) = true := by decide +kernel

def costs8_4 : Tree := (.fork 74300 (.fork 5206 (.fork 397 cost8_4_0 (.fork 4573 cost8_4_1 cost8_4_2)) (.fork 7373 cost8_4_3 (.fork 70284 cost8_4_4 cost8_4_5))) (.fork 1123416 (.fork 78652 cost8_4_6 (.fork 1118538 cost8_4_7 cost8_4_8)) (.fork 17901724 (.fork 1194124 cost8_4_9 cost8_4_10) (.fork 286410888 cost8_4_11 cost8_4_12))))

theorem costs8_4_ok : costs8_4.check (testPrice moments8 35 false) = true :=
  (Bool.and_eq_true _ _ |>.mpr ⟨(Bool.and_eq_true _ _ |>.mpr ⟨(Bool.and_eq_true _ _ |>.mpr ⟨cost8_4_0_ok,(Bool.and_eq_true _ _ |>.mpr ⟨cost8_4_1_ok,cost8_4_2_ok⟩)⟩),(Bool.and_eq_true _ _ |>.mpr ⟨cost8_4_3_ok,(Bool.and_eq_true _ _ |>.mpr ⟨cost8_4_4_ok,cost8_4_5_ok⟩)⟩)⟩),(Bool.and_eq_true _ _ |>.mpr ⟨(Bool.and_eq_true _ _ |>.mpr ⟨cost8_4_6_ok,(Bool.and_eq_true _ _ |>.mpr ⟨cost8_4_7_ok,cost8_4_8_ok⟩)⟩),(Bool.and_eq_true _ _ |>.mpr ⟨(Bool.and_eq_true _ _ |>.mpr ⟨cost8_4_9_ok,cost8_4_10_ok⟩),(Bool.and_eq_true _ _ |>.mpr ⟨cost8_4_11_ok,cost8_4_12_ok⟩)⟩)⟩)⟩)

end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
