import Uniform2754ChainRimPostLagFirst
import Uniform2754ChainLateProofSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000

/-- j is the zero-based failing date. A normalized one agrees with the original
direction at j. d specifies the first normalized one, using zero-based offsets. -/
def pattern (j d n : ℕ) (r : Ticket) : Prop :=
  ∀ b < n, (Event.turn r (j+1+b) = Event.turn r j ↔ b=d)

def Free (j n : ℕ) (F : Ticket → ℚ) :=
  ∀ b < n, ∀ h : j+1+b < 46, ∀ r, F (toggle _ h r) = F r

theorem half (j d n : ℕ) (F : Ticket → ℚ) (h : j+1+n < 46) (f : Free j (n+1) F) :
    2 * keep F (pattern j d (n+1)) = keep F (pattern j d n) := by
  have succ (r : Ticket) : pattern j d (n+1) r ↔
      pattern j d n r ∧ (Event.turn r (j+1+n) = Event.turn r j ↔ n=d) := by
    exact ⟨fun q => ⟨fun i hi => q i (by omega),q n (by omega)⟩,
      fun q i hi => if a : i=n then a.symm ▸ q.2 else q.1 i (by omega)⟩
  let p := (involutiveToggle (j+1+n) h).toPerm
  unfold keep
  rw [two_mul]
  conv_lhs => lhs; rw [←Equiv.sum_comp p (fun r => if pattern j d (n+1) r then F r else 0)]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  have small : pattern j d n (toggle (j+1+n) h r) ↔ pattern j d n r := by
    unfold pattern
    apply forall_congr'
    intro b
    apply forall_congr'
    intro hb
    rw [toggleTurn,toggleTurn,if_neg (by omega),if_neg (by omega)]
  change (if pattern j d (n+1) (toggle _ h r) then F (toggle _ h r) else 0) + _ = _
  simp only [succ,small,f n (by omega) h,toggleTurn,if_pos,if_neg (by omega : j+1+n ≠ j)]
  by_cases a : n=d <;> cases Event.turn r (j+1+n) <;> cases Event.turn r j <;> simp [a]

theorem price (j d n : ℕ) (F : Ticket → ℚ) (h : j+1+n ≤ 46) (f : Free j n F) :
    (2:ℚ)^n * keep F (pattern j d n) = ∑ r, F r := by
  induction n with
  | zero => simp [keep,pattern]
  | succ n ih =>
    rw [pow_succ,mul_assoc,half j d n F (by omega) f]
    exact ih (by omega) (fun i hi => f i (by omega))
#print axioms price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
