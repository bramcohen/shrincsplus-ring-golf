import Uniform2754OrderedStartTeams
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

variable {H : Fin n → Ticket → Prop} {w : Contacts.Path} {xs : List (Cover.Mark (Fin n))}
    {E : ℕ → ℕ → ℚ}

def opening (k : Fin 3) (s j : ℕ) (P : Ticket → Prop) (H : Fin n → Ticket → Prop)
    (w : Contacts.Path) (xs : List (Cover.Mark (Fin n))) (S : Fin n → Finset Seed)
    (flags : Fin n → Bool) (a : Lanes n) :=
  jointRate k s j P H w xs (occupied a) *
    ∏ i, Account.reserve (S i).card (initialAccounts (j+1) s flags i) s (a i)

theorem tagCostEq {a : Tagged n} (dates : Account.calendar s bs)
    (ok : admittedForm bs g q f M flags a) :
    tagCost k s j P H w xs S flags g bs E a =
      opening k s j P H w xs S flags (taggedStart g bs a) *
        (chainCost g bs (taggedRoute g bs a) * a.1.cost E) := by
  have sub : a.1.live ⊆ a.1.all := a.1.property
  unfold tagCost archiveCost Archive.price Account.ledger Archive.rate taggedRoute Archive.route
  rw [if_pos sub,routeCost ok.2.2.1 dates]
  have eq : markedRate bs a.2 = rankPortion a.2.tracks a.2.masks bs := rfl
  rw [eq]
  unfold opening taggedStart Archive.initial Teams.cost
  ring

theorem evaluateJoint {F : ℕ → Lanes n → ℚ} (dates : Account.calendar s bs) (hs : s ≤ 36)
    (low : ∀ z, 0 ≤ F 36 z) (atEnd : ∀ t : Teams n, t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n, (∀ i, a i = .centered ↔ flags i = true) → a ∈ A)
    (V : Finset (Tagged n)) (valid : ∀ a ∈ V, admittedForm bs g q f M flags a) :
    ∑ a ∈ V, tagCost k s j P H w xs S flags g bs E a ≤
      ∑ a ∈ A, opening k s j P H w xs S flags a * F s a := by
  have m (a) (ha : a ∈ V) := start (taggedStart g bs a) (valid a ha).2.2.2
  rw [←sum_fiberwise_of_maps_to m]
  apply sum_le_sum
  intro a _
  have nn : 0 ≤ opening k s j P H w xs S flags a :=
    mul_nonneg (jointRateNN ..) (prod_nonneg fun i _ =>
      solvent (accountsSound hs (j+1) flags i) _ _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Account.sweep (fun b : Tagged n => b.1.final) (fun b => b.1.cost E) low (fun b => atEnd b.1)
      dates localFees a (taggedRoute g bs) (V.filter (fun b => taggedStart g bs b = a)) ?_ ?_) nn)
  · rw [mul_sum]
    refine le_of_eq (sum_congr rfl ?_)
    intro b hb
    obtain ⟨p,e⟩ := mem_filter.mp hb
    rw [tagCostEq dates (valid b p),e]
  · intro b hb
    obtain ⟨p,e⟩ := mem_filter.mp hb
    rw [←e]
    exact actsOn dates (valid b p)
  exact fun i mi r mr => uniqueRows (valid i (mem_filter.mp mi).1) (valid r (mem_filter.mp mr).1)

#print axioms Seeds.evaluateJoint
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
