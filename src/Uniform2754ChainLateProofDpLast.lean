import Uniform2754ChainLateProofDpFull
import Uniform2754ChainLateProofDpAdmission

/-! The actual final step admits the profile in each permitted resolution mode. -/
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

theorem lastActive (z : Trace n j) :
    dayActive z j ↔ (z (Fin.last j)).1.card ≠ 0 ∨ (z (Fin.last j)).2.card ≠ 0 := by
  unfold dayActive
  rw [decide_eq_true_eq]
  simp only [seen,mem_union,←Nat.pos_iff_ne_zero,card_pos,Finset.Nonempty]
  constructor
  · rintro ⟨i,h,m|m⟩
    · exact .inl ⟨i,m⟩
    · exact .inr ⟨i,m⟩
  · rintro (⟨i,m⟩|⟨i,m⟩)
    · exact ⟨i,by omega,.inl m⟩
    · exact ⟨i,by omega,.inr m⟩

theorem lastFlags (z : Trace n j) (pend : Bool)
    (hp : pend ↔ (z (Fin.last j)).2.card ≠ 0) :
    stepFlags (startDate j) (CensusDp.base j) j (z (Fin.last j)).1.card
      (flagsAt k x y z j) pend false = flagsAt k x y z (j+1) := by
  have bj : CensusDp.base j ≤ j := by unfold CensusDp.base; omega
  have sj : startDate j ≤ j := (Nat.sub_le _ _).trans bj
  have sub : dayExtra k x y z j → dayActive z j := by
    simp only [dayExtra,dayActive,decide_eq_true_eq]
    exact fun ⟨i,m,_⟩ => ⟨i,m⟩
  unfold flagsAt
  rw [record,flag_last]
  simp only [stepFlags,sj,bj,true_and,ne_eq,not_true_eq_false,false_or,
    Bool.false_eq_true,or_false,or_iff_right_of_imp sub]
  simp only [lastActive,hp,ne_eq,or_comm]

theorem lastProfile (long : 12 ≤ j) {p : Profile} {z : Trace n j} {count : ℕ}
    (test : finalTest k x y z count p) (pend : Bool)
    (hp : pend ↔ (z (Fin.last j)).2.card ≠ 0) (mode : ℕ)
    (hm : mode ∈ range (if pend then 3 else 1)) :
    let live := (z (Fin.last j)).1.card
    admitsProfile j (CensusDp.base j) (live + (if mode = 2 then 1 else 0)) count
      (stepFlags (startDate j) (CensusDp.base j) j live (flagsAt k x y z j) pend false)
      p.recent p.high p.mid = true := by
  dsimp only
  rw [lastFlags z pend hp]
  apply dpAdmission long test
  rw [lastActive]
  rw [mem_range] at hm
  by_cases e : pend = true
  · exact fun _ => .inr (hp.mp e)
  · rw [if_neg e] at hm
    simp only [if_neg (show mode ≠ 2 by omega),Nat.add_zero]
    exact Or.inl

def finalHistory (k : Fin 3) (x : Ticket) (y : Bucket n) (z : Trace n j)
    (count bucket : ℕ) (live dead : List ℕ) : Hist :=
  ⟨(z (Fin.last j)).1.card,decide ((z (Fin.last j)).2.card ≠ 0),count,
    flagsAt k x y z j,live,dead,bucket⟩

theorem trace_finalOp (long : 12 ≤ j) {p : Profile} {z : Trace n j} {s : Finset (Fin n)}
    (h : realizes k x y p z s) (bucket : ℕ) (live dead : List ℕ)
    (sub : live.length ≤ (z (Fin.last j)).1.card)
    (price : List ℕ → List ℕ → ℕ → Bool → ℚ) :
    let st := finalHistory k x y z (historySet z (resetDate j) (j+1)).card bucket live dead
    finalOp j price p.recent p.high p.mid st =
      finalWeight j st * price (finalMasks j st).1 (finalMasks j st).2 j true := by
  dsimp only
  apply final_eq _ _ _ _ _ _ sub
  exact lastProfile long (final_test long h) _ (by simp [finalHistory])

#print axioms lastProfile
#print axioms trace_finalOp
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
