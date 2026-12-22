import Uniform2754OrderedStartMerge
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

def tagCost (k : Fin 3) (s j : ℕ) (P : Ticket → Prop) (H : Fin n → Ticket → Prop)
    (w : Contacts.Path) (xs : List (Cover.Mark (Fin n))) (S : Fin n → Finset Seed)
    (flags : Fin n → Bool) (g : ℕ) (bs : List ℕ) (E : ℕ → ℕ → ℚ) (a : Tagged n) :=
  (a.2.rate bs * archiveCost k s j P H w xs S flags g bs a.1.all a.1.live E a.2) *
    markedRate bs a.2

def rowEvent (D : Finset Tape) (I : Finset (Teams n)) (s B q f : ℕ) (bs : List ℕ)
    (flags : Fin n → Bool) (z : Round n) :=
  ∃ i ∈ I, z.2.1 ∈ D ∧ Account.qualifies s B q f bs i.all i.live flags z.1 z.2.1 z.2.2

theorem jointTeams {xs : List (Cover.Mark (Fin n))} {frame : FrameOf} {p : Tapes (Fin n)}
    {D : Finset Tape} {S : Fin n → Finset Seed} {H : Fin n → Ticket → Prop}
    (w : Contacts.Path) (e : Cover.Complete frame p (j+1) 11 xs)
    (hj : j < 26) (lo : j+1+10 ≤ s) (hi : s ≤ 46)
    (target : Exposed k (j+1) P) (past : ∀ i, Exposed k (j+1) (H i))
    (reprU : ∀ r ∈ D, represented k (j+1) s y P (goalSeed (j+1) r))
    (reprS : ∀ i, ∀ r ∈ S i, represented k (j+1) s y
      (_root_.Uniform2754.OrderedStart.Pivot.prior k j w xs H i) r)
    (flags : Fin n → Bool) (g : ℕ) (bs : List ℕ) (E : ℕ → ℕ → ℚ)
    (dates : Account.calendar s bs) (hs : s ≤ 36)
    (tbl : ∀ i : Teams n, table8 i.live.card (i.all.card-i.live.card) ≤ i.cost E)
    (pos : ∀ i : Teams n, 0 ≤ i.cost E)
    (hq : n ≤ q) (vr : Wave.valid q f) (M : Policies)
    (stable : ∀ i, Coins.stable (S i)) (inv : ∀ (b : Bonus n) t, Coins.shift b t ∈ D → t ∈ D) (I : Finset (Teams n)) :
    ∃ V : Finset (Tagged n),
      (∀ a ∈ V, admittedForm bs g q f M flags a) ∧
      wholeMean S (fun z => Contacts.Masks.ind (rowEvent D I s (j+1) q f bs flags z)) ≤
        ∑ a ∈ V, tagCost k s j P H w xs S flags g bs E a := by
  choose U pass pay using fun i : Teams n => jointMerge w e hj lo hi target past reprU reprS
    flags i.all i.live g bs E dates (tbl i) (pos i) hs hq vr M stable inv
  refine ⟨I.sigma U,?_,?_⟩
  · rintro ⟨i,u⟩ hu
    exact pass i u (mem_sigma.mp hu).2
  refine le_trans (Account.allTeams I S (fun i z => z.2.1 ∈ D ∧
    Account.qualifies s (j+1) q f bs i.all i.live flags z.1 z.2.1 z.2.2)) ?_
  rw [sum_sigma]
  exact sum_le_sum fun i _ => pay i

#print axioms Seeds.jointTeams
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
