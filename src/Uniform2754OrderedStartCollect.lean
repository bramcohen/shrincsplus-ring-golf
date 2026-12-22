import Uniform2754OrderedStartAnchor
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

theorem collect {I J : Type} [DecidableEq J] (D : Finset I) (U : I → Finset J) (F : I → J → ℚ) :
    (∑ t ∈ D, ∑ u ∈ U t, F t u) =
      ∑ u ∈ D.biUnion U, ∑ t ∈ D.filter (fun t => u ∈ U t), F t u := by
  simp_rw [sum_filter]
  rw [sum_comm (s:=D.biUnion U)]
  apply sum_congr rfl
  intro t ht
  rw [←sum_filter]
  have e : (D.biUnion U).filter (fun u => u ∈ U t) = U t := by
    ext u
    exact mem_filter.trans (and_iff_right_of_imp fun hu => mem_biUnion.mpr ⟨t,ht,hu⟩)
  rw [e]

def archiveCost (k : Fin 3) (s j : ℕ) (P : Ticket → Prop) (H : Fin n → Ticket → Prop)
    (w : Contacts.Path) (xs : List (Cover.Mark (Fin n))) (S : Fin n → Finset Seed)
    (flags : Fin n → Bool) (g : ℕ) (bs : List ℕ) (T K : Finset (Fin n))
    (E : ℕ → ℕ → ℚ) (u : Archive n) :=
  jointRate k s j P H w xs (occupied (u.initial g bs T K)) *
    u.price S (initialAccounts (j+1) s flags) s g bs T K E

theorem collectPrice {xs : List (Cover.Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)}
    {D : Finset Tape} {S : Fin n → Finset Seed} {H : Fin n → Ticket → Prop}
    (w : Contacts.Path) (e : Cover.Complete f p (j+1) 11 xs)
    (hj : j < 26) (lo : j+1+10 ≤ s) (hi : s ≤ 46)
    (target : Exposed k (j+1) P) (past : ∀ i, Exposed k (j+1) (H i))
    (reprU : ∀ r ∈ D, represented k (j+1) s y P (goalSeed (j+1) r))
    (reprS : ∀ i, ∀ r ∈ S i, represented k (j+1) s y
      (_root_.Uniform2754.OrderedStart.Pivot.prior k j w xs H i) r)
    (flags : Fin n → Bool) (T K : Finset (Fin n)) (v : DrawRanks n)
    (g : ℕ) (bs : List ℕ) (E : ℕ → ℕ → ℚ) (dates : Account.calendar s bs)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0 ≤ E K.card (T.card-K.card)) (hs : s ≤ 36)
    (U : Tape → Finset (Archive n))
    (ok : ∀ t ∈ D, ∀ u ∈ U t, 0 ≤ u.rate bs ∧
      (∀ i, u.initial g bs T K i = .centered ↔ flags i = true) ∧
      ∃ x, u.admits (j+1) t s g (initialAccounts (j+1) s flags) bs T K x) :
    (∑ t ∈ D, ∑ u ∈ U t, u.rate bs * receipt (j+1) s g S flags bs T K v t u) ≤
      (Fintype.card Tape : ℚ) * ∑ u ∈ D.biUnion U,
        u.rate bs * archiveCost k s j P H w xs S flags g bs T K E u := by
  rw [collect,mul_sum]
  apply sum_le_sum
  intro u hu
  obtain ⟨t,ht,mem⟩ := mem_biUnion.mp hu
  obtain ⟨nn,center,_⟩ := ok t ht u mem
  have hot (i) (h : flags i = true) : i ∈ occupied (u.initial g bs T K) := by
    simp [occupied,(center i).mpr h]
  rw [←mul_sum,mul_left_comm,archiveCost,mul_left_comm (Fintype.card Tape : ℚ)]
  refine mul_le_mul_of_nonneg_left
    (jointAdmission w e hj lo hi target past ?_ reprS flags u T K v g bs E dates tbl pos hs
      hot ?_ ⟨t,mem_filter.mpr ⟨ht,mem⟩⟩) nn
  · exact fun r hr => reprU r (mem_filter.mp hr).1
  intro r hr
  obtain ⟨d,m⟩ := mem_filter.mp hr
  exact (ok r d u m).2.2

#print axioms Seeds.collectPrice
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
