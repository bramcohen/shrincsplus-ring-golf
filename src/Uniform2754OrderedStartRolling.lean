import Uniform2754OrderedStartTag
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

theorem jointRolling {xs : List (Cover.Mark (Fin n))} {frame : FrameOf} {p : Tapes (Fin n)}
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
    (stable : ∀ i, Coins.stable (S i)) (inv : ∀ (b : Bonus n) t, Coins.shift b t ∈ D → t ∈ D) (I : Finset (Teams n))
    (Y : ℕ → Rolling.Table) (L : ℕ → Rolling.Step)
    (nn : ∀ d, Rolling.good (Y d)) (atEnd : ∀ a : Teams n, a.cost E ≤ rescale Y 36 a.final)
    (accept : ∀ d ∈ bs, Colors.accepts (n:=n) g q f d M (L d))
    (step : ∀ d ∈ bs, ∀ a, Rolling.roll (L d) (Y (d+4)) a ≤ Y d a) :
    wholeMean S (fun z => Contacts.Masks.ind (rowEvent D I s (j+1) q f bs flags z)) ≤
      ∑ a ∈ startSet flags, opening k s j P H w xs S flags a * rescale Y s a := by
  obtain ⟨V,ok,h⟩ := jointTeams w e hj lo hi target past reprU reprS flags g bs E dates hs
    tbl pos hq vr M stable inv I
  exact h.trans (evaluateJoint dates hs
    (fun _ => mul_nonneg (Nat.cast_nonneg _) (nn _ _)) atEnd (byStep dates nn accept step)
      (startSet flags) (startMem flags) V ok)

def initialCost (k : Fin 3) (s j : ℕ) (P : Ticket → Prop) (H : Fin n → Ticket → Prop)
    (w : Contacts.Path) (xs : List (Cover.Mark (Fin n))) (S : Fin n → Finset Seed)
    (flags : Fin n → Bool) (L : ℕ → Rolling.Step) :=
  ∑ a ∈ startSet flags, opening k s j P H w xs S flags a * rescale (rolled L) s a

theorem initialBound {xs : List (Cover.Mark (Fin n))} {frame : FrameOf} {p : Tapes (Fin n)}
    {D : Finset Tape} {S : Fin n → Finset Seed} {H : Fin n → Ticket → Prop}
    (w : Contacts.Path) (e : Cover.Complete frame p (j+1) 11 xs)
    (hj : j < 26) (lo : j+1+10 ≤ s) (hi : s ≤ 46)
    (target : Exposed k (j+1) P) (past : ∀ i, Exposed k (j+1) (H i))
    (reprU : ∀ r ∈ D, represented k (j+1) s y P (goalSeed (j+1) r))
    (reprS : ∀ i, ∀ r ∈ S i, represented k (j+1) s y
      (_root_.Uniform2754.OrderedStart.Pivot.prior k j w xs H i) r)
    (flags : Fin n → Bool)
    (h4 : s % 4 = 0) (hs : s ≤ 36) (stable : ∀ i, Coins.stable (S i))
    (inv : ∀ (b : Bonus n) t, Coins.shift b t ∈ D → t ∈ D)
    (wave : WaveCap n q f) (g : ℕ) (M : Policies)
    (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (budget : ∀ d ∈ datesFrom s, CarrierSupply.BinBound (n:=n) g q f d M (W d)) :
    wholeMean S (fun z => Contacts.Masks.ind (rowEvent D univ s (j+1) q f (datesFrom s) flags z)) ≤
      initialCost k s j P H w xs S flags (fun d => (binTable n (W d)).step d) := by
  let L := fun d => (binTable n (W d)).step d
  have accept : ∀ b ∈ datesFrom s, Colors.accepts (n:=n) g q f b M (L b) :=
    accept_of_menu (canonicalMenu fun b => binTable n (W b)) (fun b => binTable n (W b))
      (fun _ _ => List.mem_singleton_self _)
      (fun b _ => canonicalCovers (fun b => binTable n (W b)) b)
      (fun b m => suppliesOf (budget b m))
  exact jointRolling w e hj lo hi target past reprU reprS flags g _ endTariff
    (calendarFrom h4 hs) hs (fun _ => _root_.le_max_left _ _) (fun _ => _root_.le_max_right _ _)
    wave.hq wave.vr M stable inv univ (rolled L) L (rolledGood L)
    (tariffEnd (rolledGood L) (fun k h _ => rolledPay L k h)) accept (rolledSteps L h4 hs)

#print axioms Seeds.initialBound
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
