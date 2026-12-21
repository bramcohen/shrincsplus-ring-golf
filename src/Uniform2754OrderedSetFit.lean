import Uniform2754OrderedAssignmentBudget
import Uniform2754OrderedSubsetSum
import Uniform2754OrderedSameTotal
namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Batch

open Paired.Forest.Single Paired.Forest.Single.Prefix
open Contacts Paths Paired.Forest Paired.Forest.Single.Native Partial Paired Paired.Cut
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Short2755.Primary.RootGame.Alias29.Reentry.Cover (Tile)

variable {n j B : ℕ} {k : Fin 3} {m : Fin 9} {S : Schedule}
    {z : Core k} {A : Fin n → Finset (Core k)} {s : Ranks (Fin n)}
    {x : Ticket} {b : Bucket n}
open Return.OrbitBill

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
variable {g : List Tile} {d : ℕ}

open Continuing

variable {T : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {st : Fin n → Paired.Status} {date : Fin n → ℤ} {inner : Fin n}


namespace Conditional



open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.Offers
  (assignmentFits assignedPrice)
open Reentry.Partial.Ordered

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.Offers
open _root_.Uniform2754.OrderedAssign.Prefix (used used_card sumUsed)

def setBill (st : Fin n → Paired.Status) (t lag : ℕ)
    (g : List Tile) (R : Finset (Fin n) → ℚ) :=
  (g.length.factorial:ℚ) * ∑ T∈(univ : Finset (Fin n)).powersetCard g.length,
    (∏ b∈T,sliceFee t lag g.length (st b)) * R T

theorem sumToSets (st : Fin n → Paired.Status) (t lag : ℕ)
    (g : List Tile) (R : Finset (Fin n) → ℚ) :
    (∑ f,markers t lag st g f * R (used f)) = setBill st t lag g R := by
  unfold setBill
  rw [←sumUsed]
  apply sum_congr rfl
  intro f _
  rw [markers,_root_.Uniform2754.OrderedAssign.Prefix.used,prod_image f.injective.injOn]

def setFit (st : Fin n → Paired.Status) (j lag : ℕ)
    (A : Book n (j+1+lag)) (C : Book (n+1) (j+1+lag))
    (g : List Tile) (R : Finset (Fin n) → ℚ) :=
  ∀ T∈(univ : Finset (Fin n)).powersetCard g.length,0 ≤ R T ∧
    ∃ f : Fin g.length ↪ Fin n,used f=T ∧ ∀ i : Fin g.length,i.val=g.length-1 →
      CensusSum.total (assigned f st j lag) (f i) j (g.get i).1 lag A C ≤
        unusedCredit st f * R T

theorem setFit.allAssignments {lag : ℕ} {A : Book n (j+1+lag)} {C : Book (n+1) (j+1+lag)}
    {R : Finset (Fin n) → ℚ} (fit : setFit st j lag A C g R)
    (h4 : (j+1+lag)%4=0) (hs : j+1+lag<36) (f : Fin g.length ↪ Fin n) :
    0 ≤ R (used f) ∧ ∀ i : Fin g.length,i.val=g.length-1 →
      assignmentFits f i st j lag (unusedCredit st f * R (used f)) := by
  obtain ⟨nn,h,eq,pay⟩ := fit (used f)
    (mem_powersetCard.mpr ⟨subset_univ _,by rw [used_card,Fintype.card_fin]⟩)
  refine ⟨nn,fun i hi => CensusSum.fitsTotal j lag f i st A C h4 hs ?_⟩
  have cr : unusedCredit st h = unusedCredit st f := by
    unfold unusedCredit
    unfold _root_.Uniform2754.OrderedAssign.Prefix.used at eq
    rw [eq]
  rw [←CensusSum.sameTotal h f eq i st j lag A C,←cr]
  exact pay i hi

#print axioms sumToSets
#print axioms setFit.allAssignments
end Conditional
end
end Uniform2754.PriceBridge.OrderedReserve
