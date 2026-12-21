import Uniform2754OrderedRecent
import Uniform2754OrderedDormantDue
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers

section
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

namespace Recent
variable {i : Fin n} {R' : ℚ}

theorem defer (o : Recent w D start lag date rad P)
    (first : start ≤ s) (dates : calendar s bs)
    (one : D.Nonempty) (rows : ∀ x∈D, seenRows (play x) w g i m (X i) bs us)
    (last : ∀ x∈D,live (play x) w 36=true ↔ z i=.centered)
    (plain : z i=.none ∨ z i=.b ∨ z i=.centered)
    (cold : backward g m X z bs us i ≠ .centered)
    (ok : compatible g m X z bs us)
    (old : reserved D 0 s (fun _ => P*releaseRate lag start date rad)
      (backward g m X z bs us i) R') :
    pending w D g m X z i bs us R' := by
  induction bs generalizing s us with
  | nil =>
    cases us with
    | nil =>
      rw [calendar] at dates
      subst s
      change z i ≠ .centered at cold
      change finish w D (z i) R'
      change reserved D 0 36 _ (z i) R' at old
      rcases plain with eq|eq|eq
      · rw [eq] at old ⊢
        exact ⟨old.1,fun _ _ ne => (ne rfl).elim⟩
      · rw [eq] at old ⊢
        obtain ⟨_,_,rfl⟩ := old.2 (by simp)
        exact o.terminal
      exact (cold eq).elim
    | cons => simp [compatible] at ok
  | cons b bs ih =>
    cases us with
    | nil => simp [compatible] at ok
    | cons y us =>
      obtain ⟨eq,step,next⟩ := dates
      subst b
      rw [compatible] at ok
      obtain ⟨a,ha⟩ := one
      have models (x) (hx : x∈D) : Models (play x) w s (X i s) := (rows x hx).1
      rw [backward,earlier,ops] at old cold
      by_cases off : X i s=.dark
      · cases row : readRow g s i (m s) y with
        | nil =>
          apply deferUse off row
          have later : backward g m X z bs us i ≠ .centered := by
            intro e
            have h := (ok.1 i).1.mpr e
            simp [ops,view,off,row,Operation.finishes] at h
          rw [off,row] at old
          exact ih (by omega) next (fun x hx => (rows x hx).2.2) later ok.2
            (reserved.idle step later old)
        | cons v vs =>
          have mark (x) (hx : x∈D) :=
            (rows x hx).2.1 v (by rw [row];exact List.mem_cons_self)
          have block := (mark a ha).1
          rw [off,row] at old
          obtain ⟨_,_,rfl⟩ := old.ticket block
          apply startMark o.low off row block
          refine seenRows.enter next (o.ticket first block (fun x hx => (mark x hx).2))
            ⟨a,ha⟩ (fun x hx => (rows x hx).2.2) ?_ last
          intro x hx
          have atEnd := (models x hx).2 3 (by decide)
          have bit : ((X i s).atSlot 3).live=false := by rw [off];rfl
          rw [←atEnd,Reentry.carry] at bit
          exact bit.symm
      have zero : ((X i s).atSlot 0).central=false := by
        apply Bool.eq_false_iff.mpr
        intro h
        simp only [view,if_neg off,h,if_true] at cold
        split at cold <;> exact (cold rfl).elim
      have valid := (models a ha).1
      have toll := Reentry.incomingRuns off (by simp [zero])
      obtain ⟨_,_,rfl⟩ := old.direct off zero
      have endAt : ((X i s).atSlot 3).live=true ↔ backward g m X z bs us i=.centered := by
        rw [←(ok.1 i).1]
        simp only [ops,view,if_neg off,zero,Bool.false_eq_true,if_false]
        cases e : ((X i s).atSlot 3).live <;> simp [Operation.finishes]
      apply startRun o.low valid off endAt
      refine seenRows.enter next (o.direct first step valid toll models) ⟨a,ha⟩
        (fun x hx => (rows x hx).2.2) ?_ last
      intro x hx
      rw [doneHot,←(models x hx).2 3 (by decide),Reentry.carry]
      rfl
#print axioms defer
end Recent
end

section
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

theorem Recent.dueAt {ρ : Fin n → Lane → ℚ} {H : Fin n → Bool} {j : Tagged n} {i : Fin n}
    (o : Recent (goal B t) (S i) s lag date rad P)
    (first : 1 ≤ s) (dates : calendar s bs) (ok : admittedForm bs g q f M H j)
    (one : (restricted B g bs S j t i).Nonempty) (cold : H i=false)
    (high : ∀ l,(if l=.none then ((S i).card:ℚ) else P*releaseRate lag s date rad) ≤ ρ i l) :
    due ρ g bs j (goal B t) (restricted B g bs S j t) i := by
  have sub : restricted B g bs S j t i ⊆ S i := filter_subset _ _
  have start : taggedStart g bs j i ≠ .centered := fun eq => by
    have := (ok.2.2.2 i).mp eq
    rw [cold] at this
    contradiction
  have term (x) (hx : x∈restricted B g bs S j t i) :
      live (play x) (goal B t) 36=true ↔ terminalLane j.1.all j.1.live i=.centered := by
    rw [(inRows hx).2.2,terminalLane]
    by_cases m : i∈j.1.live
    · simp [m]
    rw [if_neg m]
    split <;> simp [m]
  let l := taggedStart g bs j i
  have guard : reserved (restricted B g bs S j t i) 0 s (fun _ => P*releaseRate lag s date rad) l
      (if l=.none then ((S i).card:ℚ) else P*releaseRate lag s date rad) := by
    constructor
    · intro eq
      rw [if_pos eq]
      exact Nat.cast_le.mpr (card_le_card sub)
    intro ne
    refine ⟨0,?_,if_neg ne⟩
    cases l <;> simp only [earliest] <;> (try split) <;> omega
  have p := (o.shrink sub).defer le_rfl dates one (fun x hx => (inRows hx).2.1) term
    (by unfold terminalLane;split_ifs <;> simp) start ok.2.2.1 guard
  exact (p.finishAt dates ok.2.2.1 (by unfold terminalLane;split_ifs <;> decide)
    (by unfold terminalLane;split_ifs <;> decide)).mono (mul_le_mul_of_nonneg_right (high l) traceNN)
#print axioms Recent.dueAt
end

end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
