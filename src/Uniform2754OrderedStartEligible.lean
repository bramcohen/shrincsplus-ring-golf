import Uniform2754OrderedStartMask
import Uniform2754OrderedStartFamily
import Uniform2754OrderedStartRolling
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Forest.Physical.Start
open Coins Coins.Account Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths Coins.Account.CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open HighSource.Return.OrbitBill

open _root_.Short2755.Primary.RootGame.Alias29 (Site)

open _root_.Uniform2754.OrderedStart.Pivot (prior depth seenExposure bounded)

namespace Seeds

variable {k : Fin 3} {d s : ℕ} {P : Ticket → Prop} {T : Finset Seed}


variable {B : ℕ} {y : Site}


variable {n j : ℕ} {b : Bucket n} {x : Ticket} {vs : Fin n → Role}



open Wide.Repair.Hybrid Coins.Account.CarrierTapePaid

variable {bs : List ℕ} {g : ℕ} {K T : Finset (Fin n)} {v : DrawRanks n}
    {S : Fin n → Finset Seed} {t : Tape} {q f : ℕ} {R : Ranks (Fin n)}
    {M : Policies} {u : Archive n} {flags : Fin n → Bool}

open HighSource.Rolling Coins.Account.Colors Coins.Account.CarrierClose
open Coins.Account.CarrierSupply Coins.Account.CarrierRolled Coins.Account.CarrierAccept

def eligible (P : Ticket → Prop) := univ.filter fun t => ∃ x, P x ∧ turnTape x = t

theorem memEligible {t : Tape} : t ∈ eligible P ↔ ∃ x, P x ∧ turnTape x = t := by
  simp only [eligible,mem_filter,mem_univ,true_and]

attribute [local irreducible] eligible

theorem invEligible (h : Exposed k B P) (hb : B ≤ 44) (b : Bonus n) (t : Tape)
    (m : Coins.shift b t ∈ eligible P) : t ∈ eligible P := by
  obtain ⟨x,hx,eq⟩ := memEligible.mp m
  let u : Coins.Pair := (t 1,t 0)
  refine memEligible.mpr ⟨HighSource.Wide.replace x 44 (tailBits u),h 44 hb _ _ _ hx,?_⟩
  rw [changeTail,eq]
  funext i
  by_cases a : i.val = 1
  · have m : i = 1 := Fin.ext a
    subst i
    rfl
  by_cases c : i.val = 0
  · have m : i = 0 := Fin.ext c
    subst i
    rfl
  simp only [Coins.shift,Coins.swapEnds,if_neg a,if_neg c]

theorem goalRepr (lo : B ≤ s) (hi : s < 46)
    (site : ∀ x, P x → (Event.path k x).site B = y) :
    ∀ t ∈ eligible P, represented k B s y P (goalSeed B t) := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := memEligible.mp ht
  have a := hx
  refine ⟨x,a,rfl,?_⟩
  rw [←site x a]
  exact (goal_copies (t:=s) (r := (turnTape x,fun _ : Fin 0 => turnTape x)) k
    (exposes_turn (readBitsOk x B (46-B)).2
      (by rw [(readBitsOk x B (46-B)).1];omega)) lo hi).1

def validCut (j s : ℕ) := s % 4 = 0 ∧ s ≤ 36 ∧ j+1+10 ≤ s

theorem defaultCut (hj : j < 26) : validCut j (censusDate j) :=
  ⟨(window hj).1,(window hj).2.1,(window hj).2.2.1⟩

structure PhysicalRow (k : Fin 3) (n j s : ℕ) where
  cut : validCut j s
  y : Site
  P : Ticket → Prop
  H : Fin n → Ticket → Prop
  w : Contacts.Path
  xs : List (Cover.Mark (Fin n))
  codes : Finset (PrefixCode n)
  exposed : Exposed k (j+1) P
  site : ∀ x, P x → (Event.path k x).site (j+1) = y
  past : ∀ i, Exposed k (j+1) (H i)
  complete : ∃ (f : FrameOf) (p : Tapes (Fin n)), Cover.Complete f p (j+1) 11 xs

namespace PhysicalRow

def ownersAt (a : PhysicalRow k n j s) :=
  _root_.Uniform2754.OrderedStart.Pivot.prior k j a.w a.xs a.H

def pools (a : PhysicalRow k n j s) (i : Fin n) :=
  family k (j+1) s a.y (a.ownersAt i)

def fee (a : PhysicalRow k n j s) (h : Fin n → Bool) (L : ℕ → Rolling.Step) :=
  initialCost k s j a.P a.H a.w a.xs a.pools h L

end PhysicalRow

#print axioms Seeds.invEligible
#print axioms Seeds.goalRepr
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
