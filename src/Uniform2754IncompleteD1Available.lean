import Uniform2754IncompleteD1ChoiceCover
import Uniform2754IncompleteD1TraceState
import Uniform2754IncompleteD1TurnFacts

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {x : Ticket} {y : Fin n → Ticket}
variable {tr : Trace n j} {H : Conditions n} {s : State}

def matchesChoice (k : Fin 3) (t : ℕ) (x : Ticket) (y : Fin n → Ticket)
    (tr : Trace n j) : Choice n → Prop
  | .idle => atTime tr t = none
  | .single i visit far =>
    atTime tr t = some (.inl (i,visit)) ∧
    (Event.path k (y i)).site t = directSite (Event.path k x) t far ∧
    Event.turn (y i) t = serviceBit (Event.turn x t) visit far ∧
    shifted ((Event.path k x).site (t+1)) ((Event.path k (y i)).site (t+1))
      (directLift (Event.turn x t) visit far)
  | .pair i o => ∃ p, atTime tr t = some (.inr p) ∧
    p (Event.turn x t) = i ∧ p (!(Event.turn x t)) = o

theorem availableHit (D : Choice n → Demand n j) (legal : Legal k x y tr)
    (le : t ≤ j) (pend : s.pending = queued tr t)
    (center : s.center = (active k x y tr t).card)
    (ready : ∀ i ∉ busy k x y tr t, ∃ fee, Dormant k x j (H i)
      (observed k x y tr t i) fee ∧ H i (y i))
    (hit : ∀ v, matchesChoice k t x y tr v → D v x y tr) :
    available D (survivors k x y tr t).card (modeOf x y tr t)
      (rowFor k n j) t s (busy k x y tr t) (observed k x y tr t) x y tr := by
  let pool := candidates (rowFor k n j) t (busy k x y tr t) (observed k x y tr t)
  let flag := freshAt k x y tr t
  have mem (i) (hi : i ∈ newUses tr t) : i ∈ pool (flag i) :=
    candidate_iff.mpr ⟨legal.inactive hi,rfl⟩
  have time (i) : observed k x y tr t i ≤ t := (pathFacts legal t).1.time i
  cases h : atTime tr t with
  | none =>
    exact .inl ⟨(idleFacts legal le h pend center rfl rfl).1,hit .idle h⟩
  | some a =>
    have lt : t < j := by
      by_contra no
      simp [atTime,no] at h
    have eq : tr ⟨t,lt⟩ = some a := by simpa [atTime,lt] using h
    refine Or.inr ⟨lt.ne,?_⟩
    cases a with
    | inl iv =>
      obtain ⟨i,v⟩ := iv
      obtain ⟨far,site,bit,lift⟩ := serves_pin _ _ _ _ (legal.single _ i v eq).2.2
      have used : i ∈ newUses tr t := by rw [uses_single h]; simp
      obtain ⟨fee,dorm,hy⟩ := ready i (legal.inactive used)
      have age := direct_age (mem i used) dorm (time i) (visit:=v) (far:=far)
        (y:=y i) ⟨⟨hy,site⟩,bit⟩
      exact ⟨flag i,.inl ⟨age,i,mem i used,v,far,hit (.single i v far) ⟨h,site,bit,lift⟩⟩⟩
    | inr p =>
      let b := Event.turn x t
      have used (c) : p c ∈ newUses tr t := by
        rw [(uses_pair h).1]
        exact mem_image.mpr ⟨c,mem_univ _,rfl⟩
      have age (c) : oldEnough (rowFor k n j) t (flag (p c)) 8 = true := by
        obtain ⟨fee,dorm,hy⟩ := ready _ (legal.inactive (used c))
        obtain ⟨off,pair⟩ := (legal.double _ p eq).2 c
        exact pair_age (mem _ (used c)) dorm (time _) (z:=c)
          (y:=y (p c)) ⟨hy,other_only off pair⟩
      have ne : p (!b) ≠ p b := (pair_injective legal _ p eq).ne (by cases b <;> decide)
      have all : (survivors k x y tr t).card = s.center :=
        (survivors_card.mpr (legal.double _ p eq).1).trans center.symm
      exact ⟨flag (p b),.inr ⟨by simp [all,age],flag (p (!b)),age _,p b,mem _ (used b),
        p (!b),mem_erase.mpr ⟨ne,mem _ (used _)⟩,hit (.pair _ _) ⟨p,h,rfl,rfl⟩⟩⟩

#print axioms availableHit
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
