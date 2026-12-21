import Uniform2754OrderedFeeSigns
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
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

variable {G d : ℕ}




open Reentry.Uniform2754.HighSource.Rolling


open Colors CarrierPaid CarrierRolled CarrierAccept


structure Book (n s : ℕ) where
  step : ℕ → Rolling.Step
  valid : ∃ (g q f : ℕ) (M : Policies),n ≤ q ∧ Wave.valid q f ∧
    ∀ d∈datesFrom s,Colors.accepts (n:=n) g q f d M (step d)

namespace Book
variable (C : Book n s) (L : Terms n)

def rate := rolledCost C.step s L.accept L.charge

theorem nonnegative (ok : L.Good) : 0 ≤ C.rate L := by
  unfold rate rolledCost
  rw [←CensusSum.startCost]
  exact sum_nonneg fun a _ => mul_nonneg (prod_nonneg fun i _ => ok i (a i))
    (mul_nonneg (Nat.cast_nonneg _) (rolledGood C.step s _))

theorem priced (ok : L.Good) (h4 : s%4=0) (hs : s<36) : L.priced s (C.rate L) := by
  obtain ⟨g,q,f,M,hq,vr,admitRows⟩ := C.valid
  exact quoteRolled C.step h4 hs hq vr admitRows L.accept L.charge ok le_rfl

def ofSupply (Φ : ℕ → CarrierAccept.Supply) (hq : n ≤ q) (vr : Wave.valid q f)
    (supply : ∀ d∈datesFrom s,Supplies (n:=n) g q f d M (Φ d)) : Book n s :=
  ⟨fun d => (Φ d).step d,g,q,f,M,hq,vr,
    fun d hd => acceptsOf (supply d hd) (stepCovers _ _)⟩
end Book

namespace Terms
variable (L : Terms n) (A : Book n s) (C : Book (n+1) s)
    (e : Option (Fin n) ≃ Fin (n+1)) (a : Fin n) (i g lag : ℕ)

def afterCost :=
  if lag ≤ g then C.rate (L.active a i s g e) else
    portionTotal (lag-g) (fun r => C.rate (L.finished a i s g (lag-g) r e))

def price :=
  _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.prefixBill
    (fun _ => A.rate (L.retired a i s g)) (min g lag) +
    L.afterCost C e a i g lag / 2^min g lag

theorem fitsPrice (ok : L.Good) (h4 : s%4=0) (hs : s<36) :
    L.Fits e a i s g lag (L.price A C e a i g lag) := by
  refine ⟨A.rate (L.retired a i s g),L.afterCost C e a i g lag,
    fun _ => A.priced _ (ok.retire a i s g) h4 hs,?_,?_,le_rfl⟩
  · intro le
    rw [afterCost,if_pos le]
    exact C.priced _ (ok.extend a i s g _ _ (fun _ => zero_le_one) e) h4 hs
  intro lt
  rw [afterCost,if_neg (not_le.mpr lt)]
  have good (r : ℕ) : (L.finished a i s g (lag-g) r e).Good :=
    ok.extend a i s g _ _ (portionNN _ _) e
  exact ⟨_,fun r _ => C.nonnegative _ (good r),fun r _ => C.priced _ (good r) h4 hs,le_rfl⟩
#print axioms fitsPrice
end Terms
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
