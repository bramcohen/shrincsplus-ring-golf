import Uniform2754CompleteRelative
import Uniform2754CompleteProfile
import Uniform2754OrderedStartLift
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

def selected (B s : ℕ) (S : Fin n → Finset Seed) (R : Finset (Fin n))
    (h : Fin n → Bool) (t : Tape) (i : Fin n) :=
  if i ∈ R then Density.poolAt B s (S i) t (h i) else S i

def guarded (B s : ℕ) (R : Finset (Fin n)) (h : Fin n → Bool)
    (t : Tape) (x : Fin n → Seed) :=
  ∀ i ∈ R, Account.live (play (x i)) (goal B t) s = h i

theorem guardEq (S : Fin n → Finset Seed) (R : Finset (Fin n)) (h : Fin n → Bool)
    (t : Tape) : Fintype.piFinset (selected B s S R h t) =
      (Fintype.piFinset S).filter (guarded B s R h t) := by
  ext x
  simp only [mem_filter,Fintype.mem_piFinset,guarded]
  constructor
  · intro u
    constructor
    · intro i
      have m := u i
      unfold selected at m
      split at m
      · exact (mem_inter.mp m).1
      exact m
    intro i hi
    have m := u i
    rw [selected,if_pos hi] at m
    simp only [Density.poolAt,mem_inter,mem_sitePool] at m
    exact m.2
  rintro ⟨u,v⟩ i
  unfold selected
  split
  next hi =>
    simp only [Density.poolAt,mem_inter,mem_sitePool]
    exact ⟨u i,v i hi⟩
  exact u i

theorem guardRelative (hs : s ≤ 36) (R : Finset (Fin n)) (h : Fin n → Bool)
    (t t' : Tape) (x x' : Fin n → Seed) (ht : remaining s t = remaining s t')
    (hx : readKey s R ((goal B t).site s) x = readKey s R ((goal B t').site s) x') :
    guarded B s R h t x ↔ guarded B s R h t' x' := by
  have w := Density.targetTranslated hs B (t:=t) (t':=t') (congrFun ht)
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have a := congrFun hx ⟨i,hi⟩
  have l := Density.seedTranslated hs (B:=B) (t:=t) (t':=t') (x:=x i) (y:=x' i)
    (Prod.mk.inj a)
  unfold Account.live Reentry.slot
  simp only [Nat.add_zero,copies.event le_rfl (l s le_rfl) (w s le_rfl)]

#print axioms Seeds.guardEq
#print axioms Seeds.guardRelative
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
