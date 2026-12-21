import Uniform2754ChainLateProofDpAdmission
import Uniform2754ChainLateProofDpRestart
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
open CensusDp

variable (z : Trace n j) (d : Fin (j+1))

theorem active_iff :
    dayActive z d.val ↔ (z d).1.card ≠ 0 ∨ (z d).2.card ≠ 0 := by
  simp only [dayActive,decide_eq_true_eq,seen,mem_union,←Nat.pos_iff_ne_zero,
    card_pos,Finset.Nonempty]
  constructor
  · rintro ⟨i,h,m|m⟩
    · exact .inl ⟨i,m⟩
    · exact .inr ⟨i,m⟩
  · rintro (⟨i,m⟩|⟨i,m⟩)
    · exact ⟨i,d.isLt,.inl m⟩
    · exact ⟨i,d.isLt,.inr m⟩

theorem extra_iff (center : ∀ i ∈ (z d).1, together k x (y i) d.val) :
    dayExtra k x y z d.val ↔ ∃ i ∈ (z d).2, 1 < rawFactor k x (y i) j (d.val+1) := by
  simp only [dayExtra,decide_eq_true_eq,seen,mem_union]
  constructor
  · rintro ⟨i,⟨h,m|m⟩,lt⟩
    · rw [Ranked.retained_unit (center i m)] at lt
      exact (lt_irrefl _ lt).elim
    · exact ⟨i,m,lt⟩
  · rintro ⟨i,m,lt⟩
    exact ⟨i,⟨d.isLt,.inr m⟩,lt⟩

theorem flags_step (extra direct : Bool)
    (ex : extra = dayExtra k x y z d.val)
    (act : (z d).2.card ≠ 0 ∨ forming z d.val ↔ extra ∨ direct) :
    stepFlags (startDate j) (CensusDp.base j) d.val (z d).1.card
      (flagsAt k x y z d.val) extra direct = flagsAt k x y z (d.val+1) := by
  subst extra
  unfold flagsAt
  rw [record]
  simp only [stepFlags,ne_eq,not_true_eq_false,false_or,flagDay,Bool.or_eq_true,decide_eq_true_eq,active_iff,or_assoc,
    show ¬(z d).2.card = 0 ∨ forming z d.val ↔ _ from act]
  congr 1
  apply propext
  tauto

#print axioms flags_step
#print axioms extra_iff
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
