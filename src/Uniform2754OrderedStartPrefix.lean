import Uniform2754OrderedStartNumeric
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

namespace Prefix

abbrev PrefixBits (B : ℕ) := Fin 64 × Bits B

def word (B : ℕ) (x : Ticket) : PrefixBits B :=
  (x.1.1,fun i => Event.turn x i.val)

def zeroRank (x : Ticket) : Ticket := (x.1,0)

def fixed (a : PrefixBits B) (x : Ticket) := x.2 = 0 ∧ word B x = a

theorem fixedExposure (k : Fin 3) (hb : B ≤ 46) (a : PrefixBits B) : Exposed k B (fixed a) := by
  rintro t ht n x r ⟨u,v⟩
  refine ⟨(HighSource.Wide.ranks x t r).trans u,Eq.trans ?_ v⟩
  refine Prod.ext (HighSource.Wide.owner x t r) ?_
  funext i
  exact HighSource.Wide.before x t r (by omega : i.val < t) (by omega)

theorem fixedSelf (B : ℕ) (x : Ticket) : fixed (word B x) (zeroRank x) :=
  ⟨rfl,rfl⟩

theorem sameSite {x z : Ticket} (k : Fin 3) (h : word B x = word B z)
    (t : ℕ) (ht : t ≤ B) : (Event.path k x).site t = (Event.path k z).site t := by
  induction t with
  | zero =>
    apply Fin.ext
    change x.1.1.val % Event.width k = z.1.1.val % Event.width k
    rw [show x.1.1 = z.1.1 from (Prod.mk.inj h).1]
  | succ t ih =>
    rw [Contacts.Path.follows,Contacts.Path.follows,ih (by omega)]
    exact congrArg _ (congrFun (congrArg Prod.snd h) ⟨t,by omega⟩)

theorem sameFrame {x z : Ticket} (k : Fin 3) (h : word (j+1) x = word (j+1) z) :
    siblingFrame (Event.path k x) j = siblingFrame (Event.path k z) j := by
  have d : (Event.path k x).dir j = (Event.path k z).dir j :=
    congrFun (congrArg Prod.snd h) ⟨j,by omega⟩
  unfold siblingFrame Sibling
  rw [sameSite k h j (by omega),d]

theorem fixedBound (a : PrefixBits B) {U : Finset Ticket} (h : ∀ x ∈ U, fixed a x) :
    U.card ≤ 2^(46-B) := by
  let tail := fun (x : Ticket) (i : Fin (46-B)) => Event.turn x (B + i.val)
  rw [←bitCount (46-B),←card_univ]
  refine card_le_card_of_injOn tail (fun _ _ => mem_univ _) ?_
  intro x hx z hz eq
  have w := (h x hx).2.trans (h z hz).2.symm
  apply HighSource.Wide.sampleInj
  refine Prod.ext ((Prod.mk.inj w).1) (Prod.ext ?_ ((h x hx).1.trans (h z hz).1.symm))
  funext i
  by_cases d : i.val < B
  · exact congrFun (congrArg Prod.snd w) ⟨i.val,d⟩
  have r := congrFun eq ⟨i.val-B,by omega⟩
  simp only [tail,Nat.add_sub_of_le (le_of_not_gt d)] at r
  exact r

#print axioms fixedExposure
#print axioms fixedSelf
#print axioms sameFrame
#print axioms fixedBound
end Prefix
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
