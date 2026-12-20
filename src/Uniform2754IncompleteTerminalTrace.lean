import Uniform2754IncompleteTerminalPush
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteWord (push)
open _root_.Uniform2754.IncompleteEndFold (MDist)

structure Trace where
  mask : ℕ
  live : ℕ
  marks : ℕ
  weight : ℚ≥0

variable {X Y : Type}

def Trace.extend (q : Trace) (D : Outcomes X) (tag : Bool) (x : X) : Trace :=
  ⟨q.mask &&& D.mask x,q.live+(D.stays x).toNat,q.marks+tag.toNat,q.weight*D.weight x⟩

def Trace.atState (q : Trace) : MDist := fun M I R =>
  if q.mask = M ∧ q.live = I ∧ q.marks = R then q.weight else 0

def distribution (S : Finset Y) (q : Y → Trace) : MDist := fun M I R =>
  ∑ y ∈ S, (q y).atState M I R

theorem Trace.advance (q : Trace) (small : q.mask < 16) (D : Outcomes X) (tag : Bool)
    (x : X) (M I R : ℕ) (le : tag.toNat ≤ R) :
    (∑ m ∈ range 16, if m &&& D.mask x = M ∧ (D.stays x).toNat ≤ I then
      D.weight x * q.atState m (I-(D.stays x).toNat) (R-tag.toNat) else 0) =
      (q.extend D tag x).atState M I R := by
  rw [sum_eq_single q.mask]
  · unfold Trace.atState Trace.extend
    dsimp only
    split_ifs <;> first | rfl | exact mul_comm _ _ | rw [mul_zero] <;> omega | omega
  · intro m _ ne
    simp [Trace.atState,Ne.symm ne]
  exact fun h => (h (mem_range.mpr small)).elim

theorem pushTrace (S : Finset Y) (q : Y → Trace) (small : ∀ y ∈ S, (q y).mask < 16)
    (D : Outcomes X) (tag : Bool) (M I R : ℕ) (le : tag.toNat ≤ R) :
    push D.law 0 1 (fun m i => distribution S q m i (R-tag.toNat)) M I =
      distribution (D.items ×ˢ S) (fun z => (q z.2).extend D tag z.1) M I R := by
  rw [D.pushEq,Outcomes.update,distribution,sum_product]
  apply sum_congr rfl
  intro x _
  simp only [distribution,mul_sum,ite_sum_zero]
  rw [sum_comm]
  exact sum_congr rfl fun y hy => (q y).advance (small y hy) D tag x M I R le

#print axioms pushTrace
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
