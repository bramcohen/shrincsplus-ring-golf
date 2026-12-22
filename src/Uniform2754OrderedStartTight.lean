import Uniform2754OrderedStartCollect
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

theorem jointTight {xs : List (Cover.Mark (Fin n))} {frame : FrameOf} {p : Tapes (Fin n)}
    {D : Finset Tape} {S : Fin n → Finset Seed} {H : Fin n → Ticket → Prop}
    (w : Contacts.Path) (e : Cover.Complete frame p (j+1) 11 xs)
    (hj : j < 26) (lo : j+1+10 ≤ s) (hi : s ≤ 46)
    (target : Exposed k (j+1) P) (past : ∀ i, Exposed k (j+1) (H i))
    (reprU : ∀ r ∈ D, represented k (j+1) s y P (goalSeed (j+1) r))
    (reprS : ∀ i, ∀ r ∈ S i, represented k (j+1) s y
      (_root_.Uniform2754.OrderedStart.Pivot.prior k j w xs H i) r)
    (flags : Fin n → Bool) (T K : Finset (Fin n)) (v : DrawRanks n)
    (g : ℕ) (bs : List ℕ) (E : ℕ → ℕ → ℚ) (dates : Account.calendar s bs)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0 ≤ E K.card (T.card-K.card)) (hs : s ≤ 36)
    (hq : n ≤ q) (vr : Wave.valid q f) (M : Policies)
    (Q : Tape → Ranks ↥T → Bonus n → (Fin n → Seed) → Prop)
    (event : ∀ t A b x, x ∈ Fintype.piFinset S → Q t A b x →
      Account.offered bs q f (symbols v) (play ∘ shifts b x) (goal (j+1) (Coins.shift b t)) ∧
      (∀ i, flags i = Account.live (play (shifts b x i)) (goal (j+1) (Coins.shift b t)) s) ∧
      (∀ i, i ∈ K ↔ Account.live (play (shifts b x i)) (goal (j+1) (Coins.shift b t)) 36 = true) ∧
      terminalTrial (j+1) T K (switchRanks T v A) t b.1 x b.2)
    (eligible : ∀ t A b x, Q t A b x → t ∈ D) :
    ∃ V : Finset (Archive n),
      (∀ u ∈ V, (∃ t, u.permitted bs g q f M T K (symbols v) (j+1) t) ∧
        0 ≤ u.rate bs ∧ Account.compatible g u.masks u.tracks (terminalLane T K) bs u.rows ∧
        (∀ i, u.initial g bs T K i = .centered ↔ flags i = true)) ∧
      avg (fun t => avg (fun A => avg (fun b =>
        ∑ x ∈ Fintype.piFinset S, Contacts.Masks.ind (Q t A b x)))) ≤
        ∑ u ∈ V, u.rate bs * archiveCost k s j P H w xs S flags g bs T K E u := by
  choose U pass pay using fun t => paidAt (by omega : j+1 ≤ 44) dates hq vr (Q t) (event t) g M
  refine ⟨D.biUnion U,?_,?_⟩
  · intro u hu
    obtain ⟨t,_,m⟩ := mem_biUnion.mp hu
    obtain ⟨a,b,c,d,_⟩ := pass t u m
    exact ⟨⟨t,a⟩,b,c,d⟩
  let W := fun t => avg (fun A => avg (fun b =>
    ∑ x ∈ Fintype.piFinset S, Contacts.Masks.ind (Q t A b x)))
  have restrict : (∑ t, W t) = ∑ t ∈ D, W t := by
    symm
    apply sum_subset (subset_univ D)
    intro t _ ht
    have no : ∀ A b x, ¬ Q t A b x := fun A b x h => ht (eligible t A b x h)
    simp [W,avg,Contacts.Masks.ind,no]
  change (∑ t, W t) / (Fintype.card Tape : ℚ) ≤ _
  rw [restrict,div_le_iff₀ (by positivity),mul_comm _ (Fintype.card Tape : ℚ)]
  exact (sum_le_sum fun t _ => pay t).trans
    (collectPrice w e hj lo hi target past reprU reprS flags T K v g bs E dates tbl pos hs U
      fun t _ u hu => ⟨(pass t u hu).2.1,(pass t u hu).2.2.2⟩)

#print axioms Seeds.jointTight
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
