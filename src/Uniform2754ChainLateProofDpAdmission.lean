import Uniform2754ChainLateProofDpRecord
import Uniform2754ChainLateProofTraceFinal

/-! The terminal profile test on the actual dated trace. -/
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

def dayExtra (k : Fin 3) (x : Ticket) (y : Bucket n) (z : Trace n j) (t : ℕ) :=
  decide (∃ i, seen z i (t+1) ∧ 1 < rawFactor k x (y i) j (t+1))

def dayActive (z : Trace n j) (t : ℕ) := decide (∃ i, seen z i (t+1))

/-- The step charges pair formation immediately. Both restarts appear
in the trace on the following day, even when no lane is active today. -/
def forming (z : Trace n j) (t : ℕ) : Prop :=
  ∃ h : t+1 < j+1, 1 < (z ⟨t+1,h⟩).2.card

def flagDay (z : Trace n j) (t : ℕ) := dayActive z t || decide (forming z t)

theorem flag_last (z : Trace n j) : flagDay z j = dayActive z j := by
  simp [flagDay,forming]

def flagsAt (k : Fin 3) (x : Ticket) (y : Bucket n) (z : Trace n j) :=
  record j (dayExtra k x y z) (flagDay z)

variable {z : Trace n j}

theorem trace_older (long : 12 ≤ j) {i : ℕ} (hi : i < 3) (read : i = 0 → j%4 = 0) :
    indicator (flagsAt k x y z (j+1)) i =
      mark (traceFlag k x y z (CensusDp.base j - (12-4*i))) := by
  unfold indicator flagsAt mark
  congr 1
  apply propext
  rw [older_bit long hi read]
  simp only [dayExtra,decide_eq_true_eq,traceFlag]
  constructor
  · rintro ⟨t,lo,hi,q,m,e⟩
    exact ⟨q,t+1,by omega,by omega,m,e⟩
  · rintro ⟨q,_|t,lo,hi,m,e⟩
    · omega
    exact ⟨t,by omega,by omega,q,m,e⟩

theorem trace_current :
    (flagsAt k x y z (j+1)).testBit 3 = true ↔
    0 < (historySet z (CensusDp.base j) (j+1)).card := by
  have sub : ∀ t, dayExtra k x y z t → flagDay z t := by
    simp only [dayExtra,flagDay,Bool.or_eq_true,dayActive,decide_eq_true_eq]
    exact fun _ ⟨i,m,_⟩ => .inl ⟨i,m⟩
  rw [flagsAt,current_bit sub,card_pos]
  simp only [flagDay,Bool.or_eq_true,dayActive,decide_eq_true_eq]
  simp only [seen,Finset.Nonempty,historySet,mem_filter,
    mem_univ,true_and]
  constructor
  · rintro ⟨t,lo,lt,h⟩
    rcases h with ⟨i,h,m⟩ | ⟨h,big⟩
    · exact ⟨i,⟨t,h⟩,lo,lt,m⟩
    · obtain ⟨i,mi⟩ := card_pos.mp (Nat.zero_lt_of_lt big)
      exact ⟨i,⟨t+1,h⟩,lo.trans (Nat.le_succ _),h,mem_union.mpr (.inr mi)⟩
  · rintro ⟨i,d,lo,lt,m⟩
    exact ⟨d.val,lo,lt,.inl ⟨i,d.isLt,m⟩⟩

theorem dpAdmission (long : 12 ≤ j) {p : Profile} {count live : ℕ}
    (h : finalTest k x y z count p)
    (join : live ≠ 0 → dayActive z j) :
    admitsProfile j (CensusDp.base j) live count (flagsAt k x y z (j+1)) p.recent p.high p.mid = true := by
  have b : j-j%4 = CensusDp.base j := by unfold CensusDp.base; omega
  have cur : ((flagsAt k x y z (j+1)).testBit 3 || live ≠ 0) = true ↔
      0 < (historySet z (CensusDp.base j) (j+1)).card := by
    rw [Bool.or_eq_true,trace_current,decide_eq_true_eq]
    refine or_iff_left_of_imp ?_
    intro hl
    obtain ⟨i,m⟩ := of_decide_eq_true (join hl)
    obtain ⟨hj,m⟩ := (show ∃ hj : j < j+1, i ∈ (z ⟨j,hj⟩).1 ∪ (z ⟨j,hj⟩).2 from m)
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,⟨j,hj⟩,by change CensusDp.base j ≤ j; unfold CensusDp.base; omega,hj,m⟩⟩
  have eq4 := trace_older (k:=k) (x:=x) (y:=y) (z:=z) (i:=2) long (by decide) (by omega)
  have eq8 := trace_older (k:=k) (x:=x) (y:=y) (z:=z) (i:=1) long (by decide) (by omega)
  unfold finalTest at h
  rw [b] at h
  unfold CensusDp.base
  apply (profile_bits j live count (flagsAt k x y z (j+1)) p.recent p.high p.mid).mpr
  by_cases e : j%4 = 0
  · have eq12 := trace_older (k:=k) (x:=x) (y:=y) (z:=z) (i:=0) long (by decide) (fun _ => e)
    simpa only [cur,eq4,eq8,eq12,e,if_true,admits,mark] using h
  · simpa only [cur,eq4,eq8,e,if_false,admits,mark] using h

#print axioms dpAdmission
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
