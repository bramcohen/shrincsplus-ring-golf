import Uniform2754OrderedContractTile
import Uniform2754OrderedContractTotal
import Uniform2754OrderedAssignmentBudget
import Uniform2754OrderedKeptDraw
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

namespace CensusSum

attribute [local instance] laneFinite
namespace Contract

open _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional
open Reentry.Uniform2754.HighSource.OrderedViews (template_fits)

variable (st : Fin n → Status) (j lag : ℕ)
    (A : Book n (j+1+lag)) (C : Book (n+1) (j+1+lag))

def validStatus :=
  ∀ a,∀ u i rad paid,st a=.released u i rad paid → i<4 ∧ 4*u+i ≤ j ∧ Available rad i paid

theorem positiveCredit (ok : validStatus st j) {m : ℕ} (f : Fin m ↪ Fin n) :
    0 < unusedCredit st f := by
  refine prod_pos fun a _ => ?_
  split
  · exact zero_lt_one
  cases he : st a with
  | centered | pending => exact Nat.cast_pos.mpr Nat.one_pos
  | released u i rad paid => exact prepaidPos (ok a u i rad paid he).2.2

def slotOperator (m : ℕ) :=
  tally (fun a => sliceFee (j+1) lag m (st a))
    (adjusted (fun a => (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit (st a):ℚ)) (fun a => helper j lag (st a))) univ m

def templatePrice (shape : List Tile) :=
  if h : 0 < shape.length then
    let last : Fin shape.length := ⟨shape.length-1,by omega⟩
    (shape.length.factorial:ℚ) * slotOperator st j lag shape.length
      (tileTable last j lag (shape.get last).1 A C) ⟨0,0,0,0,0⟩
  else 0

def quote (shape : List Tile) (f : Fin shape.length ↪ Fin n) : ℚ :=
  if h : 0 < shape.length then
    let last : Fin shape.length := ⟨shape.length-1,by omega⟩
    total (assigned f st j lag) (f last) j (shape.get last).1 lag A C / unusedCredit st f
  else 0

theorem template_eq (shape : List Tile) (ne : 0 < shape.length) :
    (∑ f, markers (j+1) lag st shape f * quote st j lag A C shape f) =
      templatePrice st j lag A C shape := by
  simp only [quote,templatePrice,dif_pos ne,tile_eq]
  exact weightedTally (fun a => sliceFee (j+1) lag shape.length (st a))
    (fun a => (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit (st a):ℚ)) (fun a => helper j lag (st a)) _ _ shape.length

theorem covers (ok : validStatus st j) (h4 : (j+1+lag)%4=0) (hs : j+1+lag<36)
    {shape : List Tile} (ne : 0 < shape.length) (f : Fin shape.length ↪ Fin n) :
    0 ≤ quote st j lag A C shape f ∧ ∀ i : Fin shape.length, i.val=shape.length-1 →
      assignmentFits f i st j lag (unusedCredit st f * quote st j lag A C shape f) := by
  have pos := positiveCredit st j ok f
  simp only [quote,dif_pos ne,mul_div_cancel₀ _ pos.ne']
  refine ⟨div_nonneg (total_nonneg ..) pos.le,?_⟩
  intro i hi
  have eq : i = (⟨shape.length-1,Nat.sub_lt ne Nat.one_pos⟩ : Fin shape.length) := Fin.ext hi
  rw [eq]
  exact fitsTotal j lag f _ st A C h4 hs le_rfl

/-- It suffices to price each template against the same slot operator. -/
theorem budget (p : Fin 44) (B : ℕ) (m : Fin 9) (V : (Fin n → Status) → ℚ)
    (lag : ℕ) (eq : lag = 4*B-(p.val+1))
    (h4 : (p.val+1+lag)%4=0) (hs : p.val+1+lag<36)
    (A : Book n (p.val+1+lag)) (C : Book (n+1) (p.val+1+lag))
    (bound : ∀ st, validStatus st p.val →
      (∑ g ∈ templates (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.span
        p.val) (m.val+3), templatePrice st p.val lag A C g) ≤ V st) :
    assignmentBudget n p B m V := by
  subst lag
  intro st ok
  refine ⟨quote st p.val _ A C,?_,?_⟩
  · intro g hg f
    have len := (template_fits hg).1
    exact covers st p.val _ A C ok h4 hs (by omega) f
  refine le_trans (le_of_eq ?_) (bound st ok)
  refine sum_congr rfl fun g hg => ?_
  have len := (template_fits hg).1
  exact template_eq st p.val _ A C g (by omega)

#print axioms budget
#print axioms template_eq
#print axioms covers
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
