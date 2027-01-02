import Uniform2754LateWeightedQuick
import Uniform2754LateWeightedMoments2

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

def cost2_0_0 : Tree :=
  buildTree (eval% ((costKeys 0 0).map fun ms => (ms, quickPrice moments2 8 true ms)))

theorem cost2_0_0_ok : cost2_0_0.check (testPrice moments2 8 true) = true := by decide +kernel

def costs2_0 : Tree := cost2_0_0

theorem costs2_0_ok : costs2_0.check (testPrice moments2 8 true) = true :=
  cost2_0_0_ok

def cost2_1_0 : Tree :=
  buildTree (eval% ((costKeys 1 0).map fun ms => (ms, quickPrice moments2 9 true ms)))

theorem cost2_1_0_ok : cost2_1_0.check (testPrice moments2 9 true) = true := by decide +kernel

def costs2_1 : Tree := cost2_1_0

theorem costs2_1_ok : costs2_1.check (testPrice moments2 9 true) = true :=
  cost2_1_0_ok

def cost2_2_0 : Tree :=
  buildTree (eval% ((costKeys 2 0).map fun ms => (ms, quickPrice moments2 10 true ms)))

theorem cost2_2_0_ok : cost2_2_0.check (testPrice moments2 10 true) = true := by decide +kernel

def cost2_2_1 : Tree :=
  buildTree (eval% ((costKeys 2 1).map fun ms => (ms, quickPrice moments2 10 true ms)))

theorem cost2_2_1_ok : cost2_2_1.check (testPrice moments2 10 true) = true := by decide +kernel

def costs2_2 : Tree := (.fork 5735 cost2_2_0 cost2_2_1)

theorem costs2_2_ok : costs2_2.check (testPrice moments2 10 true) = true :=
  (Bool.and_eq_true _ _ |>.mpr ⟨cost2_2_0_ok,cost2_2_1_ok⟩)

def cost2_3_0 : Tree :=
  buildTree (eval% ((costKeys 3 0).map fun ms => (ms, quickPrice moments2 11 true ms)))

theorem cost2_3_0_ok : cost2_3_0.check (testPrice moments2 11 true) = true := by decide +kernel

def cost2_3_1 : Tree :=
  buildTree (eval% ((costKeys 3 1).map fun ms => (ms, quickPrice moments2 11 true ms)))

theorem cost2_3_1_ok : cost2_3_1.check (testPrice moments2 11 true) = true := by decide +kernel

def cost2_3_2 : Tree :=
  buildTree (eval% ((costKeys 3 2).map fun ms => (ms, quickPrice moments2 11 true ms)))

theorem cost2_3_2_ok : cost2_3_2.check (testPrice moments2 11 true) = true := by decide +kernel

def cost2_3_3 : Tree :=
  buildTree (eval% ((costKeys 3 3).map fun ms => (ms, quickPrice moments2 11 true ms)))

theorem cost2_3_3_ok : cost2_3_3.check (testPrice moments2 11 true) = true := by decide +kernel

def cost2_3_4 : Tree :=
  buildTree (eval% ((costKeys 3 4).map fun ms => (ms, quickPrice moments2 11 true ms)))

theorem cost2_3_4_ok : cost2_3_4.check (testPrice moments2 11 true) = true := by decide +kernel

def cost2_3_5 : Tree :=
  buildTree (eval% ((costKeys 3 5).map fun ms => (ms, quickPrice moments2 11 true ms)))

theorem cost2_3_5_ok : cost2_3_5.check (testPrice moments2 11 true) = true := by decide +kernel

def cost2_3_6 : Tree :=
  buildTree (eval% ((costKeys 3 6).map fun ms => (ms, quickPrice moments2 11 true ms)))

theorem cost2_3_6_ok : cost2_3_6.check (testPrice moments2 11 true) = true := by decide +kernel

def cost2_3_7 : Tree :=
  buildTree (eval% ((costKeys 3 7).map fun ms => (ms, quickPrice moments2 11 true ms)))

theorem cost2_3_7_ok : cost2_3_7.check (testPrice moments2 11 true) = true := by decide +kernel

def cost2_3_8 : Tree :=
  buildTree (eval% ((costKeys 3 8).map fun ms => (ms, quickPrice moments2 11 true ms)))

theorem cost2_3_8_ok : cost2_3_8.check (testPrice moments2 11 true) = true := by decide +kernel

def cost2_3_9 : Tree :=
  buildTree (eval% ((costKeys 3 9).map fun ms => (ms, quickPrice moments2 11 true ms)))

theorem cost2_3_9_ok : cost2_3_9.check (testPrice moments2 11 true) = true := by decide +kernel

def cost2_3_10 : Tree :=
  buildTree (eval% ((costKeys 3 10).map fun ms => (ms, quickPrice moments2 11 true ms)))

theorem cost2_3_10_ok : cost2_3_10.check (testPrice moments2 11 true) = true := by decide +kernel

def cost2_3_11 : Tree :=
  buildTree (eval% ((costKeys 3 11).map fun ms => (ms, quickPrice moments2 11 true ms)))

theorem cost2_3_11_ok : cost2_3_11.check (testPrice moments2 11 true) = true := by decide +kernel

def cost2_3_12 : Tree :=
  buildTree (eval% ((costKeys 3 12).map fun ms => (ms, quickPrice moments2 11 true ms)))

theorem cost2_3_12_ok : cost2_3_12.check (testPrice moments2 11 true) = true := by decide +kernel

def costs2_3 : Tree := (.fork 74300 (.fork 5206 (.fork 397 cost2_3_0 (.fork 4573 cost2_3_1 cost2_3_2)) (.fork 7373 cost2_3_3 (.fork 70284 cost2_3_4 cost2_3_5))) (.fork 1123416 (.fork 78652 cost2_3_6 (.fork 1118538 cost2_3_7 cost2_3_8)) (.fork 17901724 (.fork 1194124 cost2_3_9 cost2_3_10) (.fork 286410888 cost2_3_11 cost2_3_12))))

theorem costs2_3_ok : costs2_3.check (testPrice moments2 11 true) = true :=
  (Bool.and_eq_true _ _ |>.mpr ⟨(Bool.and_eq_true _ _ |>.mpr ⟨(Bool.and_eq_true _ _ |>.mpr ⟨cost2_3_0_ok,(Bool.and_eq_true _ _ |>.mpr ⟨cost2_3_1_ok,cost2_3_2_ok⟩)⟩),(Bool.and_eq_true _ _ |>.mpr ⟨cost2_3_3_ok,(Bool.and_eq_true _ _ |>.mpr ⟨cost2_3_4_ok,cost2_3_5_ok⟩)⟩)⟩),(Bool.and_eq_true _ _ |>.mpr ⟨(Bool.and_eq_true _ _ |>.mpr ⟨cost2_3_6_ok,(Bool.and_eq_true _ _ |>.mpr ⟨cost2_3_7_ok,cost2_3_8_ok⟩)⟩),(Bool.and_eq_true _ _ |>.mpr ⟨(Bool.and_eq_true _ _ |>.mpr ⟨cost2_3_9_ok,cost2_3_10_ok⟩),(Bool.and_eq_true _ _ |>.mpr ⟨cost2_3_11_ok,cost2_3_12_ok⟩)⟩)⟩)⟩)

def cost2_4_0 : Tree :=
  buildTree (eval% ((costKeys 4 0).map fun ms => (ms, quickPrice moments2 11 false ms)))

theorem cost2_4_0_ok : cost2_4_0.check (testPrice moments2 11 false) = true := by decide +kernel

def cost2_4_1 : Tree :=
  buildTree (eval% ((costKeys 4 1).map fun ms => (ms, quickPrice moments2 11 false ms)))

theorem cost2_4_1_ok : cost2_4_1.check (testPrice moments2 11 false) = true := by decide +kernel

def cost2_4_2 : Tree :=
  buildTree (eval% ((costKeys 4 2).map fun ms => (ms, quickPrice moments2 11 false ms)))

theorem cost2_4_2_ok : cost2_4_2.check (testPrice moments2 11 false) = true := by decide +kernel

def cost2_4_3 : Tree :=
  buildTree (eval% ((costKeys 4 3).map fun ms => (ms, quickPrice moments2 11 false ms)))

theorem cost2_4_3_ok : cost2_4_3.check (testPrice moments2 11 false) = true := by decide +kernel

def cost2_4_4 : Tree :=
  buildTree (eval% ((costKeys 4 4).map fun ms => (ms, quickPrice moments2 11 false ms)))

theorem cost2_4_4_ok : cost2_4_4.check (testPrice moments2 11 false) = true := by decide +kernel

def cost2_4_5 : Tree :=
  buildTree (eval% ((costKeys 4 5).map fun ms => (ms, quickPrice moments2 11 false ms)))

theorem cost2_4_5_ok : cost2_4_5.check (testPrice moments2 11 false) = true := by decide +kernel

def cost2_4_6 : Tree :=
  buildTree (eval% ((costKeys 4 6).map fun ms => (ms, quickPrice moments2 11 false ms)))

theorem cost2_4_6_ok : cost2_4_6.check (testPrice moments2 11 false) = true := by decide +kernel

def cost2_4_7 : Tree :=
  buildTree (eval% ((costKeys 4 7).map fun ms => (ms, quickPrice moments2 11 false ms)))

theorem cost2_4_7_ok : cost2_4_7.check (testPrice moments2 11 false) = true := by decide +kernel

def cost2_4_8 : Tree :=
  buildTree (eval% ((costKeys 4 8).map fun ms => (ms, quickPrice moments2 11 false ms)))

theorem cost2_4_8_ok : cost2_4_8.check (testPrice moments2 11 false) = true := by decide +kernel

def cost2_4_9 : Tree :=
  buildTree (eval% ((costKeys 4 9).map fun ms => (ms, quickPrice moments2 11 false ms)))

theorem cost2_4_9_ok : cost2_4_9.check (testPrice moments2 11 false) = true := by decide +kernel

def cost2_4_10 : Tree :=
  buildTree (eval% ((costKeys 4 10).map fun ms => (ms, quickPrice moments2 11 false ms)))

theorem cost2_4_10_ok : cost2_4_10.check (testPrice moments2 11 false) = true := by decide +kernel

def cost2_4_11 : Tree :=
  buildTree (eval% ((costKeys 4 11).map fun ms => (ms, quickPrice moments2 11 false ms)))

theorem cost2_4_11_ok : cost2_4_11.check (testPrice moments2 11 false) = true := by decide +kernel

def cost2_4_12 : Tree :=
  buildTree (eval% ((costKeys 4 12).map fun ms => (ms, quickPrice moments2 11 false ms)))

theorem cost2_4_12_ok : cost2_4_12.check (testPrice moments2 11 false) = true := by decide +kernel

def costs2_4 : Tree := (.fork 74300 (.fork 5206 (.fork 397 cost2_4_0 (.fork 4573 cost2_4_1 cost2_4_2)) (.fork 7373 cost2_4_3 (.fork 70284 cost2_4_4 cost2_4_5))) (.fork 1123416 (.fork 78652 cost2_4_6 (.fork 1118538 cost2_4_7 cost2_4_8)) (.fork 17901724 (.fork 1194124 cost2_4_9 cost2_4_10) (.fork 286410888 cost2_4_11 cost2_4_12))))

theorem costs2_4_ok : costs2_4.check (testPrice moments2 11 false) = true :=
  (Bool.and_eq_true _ _ |>.mpr ⟨(Bool.and_eq_true _ _ |>.mpr ⟨(Bool.and_eq_true _ _ |>.mpr ⟨cost2_4_0_ok,(Bool.and_eq_true _ _ |>.mpr ⟨cost2_4_1_ok,cost2_4_2_ok⟩)⟩),(Bool.and_eq_true _ _ |>.mpr ⟨cost2_4_3_ok,(Bool.and_eq_true _ _ |>.mpr ⟨cost2_4_4_ok,cost2_4_5_ok⟩)⟩)⟩),(Bool.and_eq_true _ _ |>.mpr ⟨(Bool.and_eq_true _ _ |>.mpr ⟨cost2_4_6_ok,(Bool.and_eq_true _ _ |>.mpr ⟨cost2_4_7_ok,cost2_4_8_ok⟩)⟩),(Bool.and_eq_true _ _ |>.mpr ⟨(Bool.and_eq_true _ _ |>.mpr ⟨cost2_4_9_ok,cost2_4_10_ok⟩),(Bool.and_eq_true _ _ |>.mpr ⟨cost2_4_11_ok,cost2_4_12_ok⟩)⟩)⟩)⟩)

end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
