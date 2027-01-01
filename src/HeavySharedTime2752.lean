import HeavyCloseDual2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Shared

structure Sync (r s : Row) (t : ℕ) : Prop where
  width : r.width = s.width
  lanes : r.lanes = s.lanes
  beforeLeft : t+8 < r.last
  beforeRight : t+8 < s.last
  window : (t < r.start ∧ t < s.start) ∨
    (r.start = s.start ∧ r.block = s.block ∧ r.grouped = s.grouped)

namespace Sync
variable {r s : Row} {t : ℕ} (h : Sync r s t)
include h

theorem lt : t < r.last ∧ t < s.last := by
  have l := h.beforeLeft
  have u := h.beforeRight
  omega

theorem last : (t == r.last) = false ∧ (t == s.last) = false :=
  ⟨beq_eq_false_iff_ne.mpr h.lt.1.ne,beq_eq_false_iff_ne.mpr h.lt.2.ne⟩

theorem reset (x : State) : x.reset r t = x.reset s t := by
  rcases h.window with ⟨a,b⟩|⟨a,_,b⟩
  · simp [State.reset,a.ne,b.ne]
  simp only [State.reset,a,b]

theorem refund (x : State) : rebate r t x = rebate s t x := by
  simp [rebate,not_le.mpr h.beforeLeft,not_le.mpr h.beforeRight]

theorem activation (x : State) (i next w : ℕ) (a : Bool) :
    activate r t x i next w a = activate s t x i next w a := by
  rcases h.window with ⟨u,v⟩|⟨u,_,_⟩
  · simp only [activate,State.slots,State.total,h.lanes,h.width,h.refund,u,v,if_true]
  simp only [activate,State.slots,State.total,h.lanes,h.width,h.refund,u]

theorem move (x : State) (i base mode : ℕ) :
    moves r t x i base mode = moves s t x i base mode := by
  have act (j w : ℕ) : activate r t x i j w = activate s t x i j w :=
    funext fun a => h.activation x i j w a
  simp only [moves,h.last.1,h.last.2,h.refund,act]

end Sync

#print axioms Sync.lt
#print axioms Sync.last
#print axioms Sync.reset
#print axioms Sync.refund
#print axioms Sync.activation
#print axioms Sync.move
end ClosePool.Shared
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
