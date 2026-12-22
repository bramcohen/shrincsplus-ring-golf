import Uniform2754OrderedContractCompare
import Uniform2754OrderedContractCenter
import Uniform2754OrderedContractAggregate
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

theorem below_add {R S X Y : Op} (h : Below R S) (g : Below X Y) :
    Below (R+X) (S+Y) := by
  intro T U nn le
  obtain ⟨a,b⟩ := h T U nn le
  obtain ⟨c,d⟩ := g T U nn le
  exact ⟨add_nonneg a c,add_le_add b d⟩

theorem below_scale {x y : ℚ} {R S : Op} (hx : 0 ≤ x) (hxy : x ≤ y)
    (h : Below R S) : Below (x • R) (y • S) := by
  intro T U nn le
  obtain ⟨a,b⟩ := h T U nn le
  exact ⟨smul_nonneg hx a,fun c => mul_le_mul hxy (b c) (a c) (hx.trans hxy)⟩

theorem below_step {p q : Lane → ℚ} (nn : ∀ i, 0 ≤ p i) (le : ∀ i, p i ≤ q i) :
    Below (step p) (step q) := by
  intro T U pos h
  refine ⟨step_pos nn _ pos,fun c => ?_⟩
  rw [step_apply,step_apply]
  refine sum_le_sum fun l _ => ?_
  exact mul_le_mul (le l) (h _) (pos _) ((nn l).trans (le l))

theorem below_free : Below free free := by
  unfold free
  exact below_step (fun l => by split <;> simp) (fun _ => le_rfl)

theorem below_units : Below (single .centered) (single .centered) := by
  unfold single
  exact below_step (fun l => by split <;> simp) (fun _ => le_rfl)

theorem below_one : Below 1 1 := fun _ _ nn le => ⟨nn,le⟩

theorem release_bound : Below ordinary free := by
  unfold ordinary free
  apply below_step
  · intro l
    split <;> simp
  intro l
  cases l <;> simp

def centerWeight (lag : ℕ) := 1/(2:ℚ)^lag

def centerOffer (lag : ℕ) : ℚ × Op :=
  (0,centerWeight lag • single .centered +
    (1-centerWeight lag) • (1 + (2/2048:ℚ) • free))

theorem centered_bound (j lag m : ℕ) :
    SlotBelow (slotPair j lag m .centered) (centerOffer lag) := by
  have le : centerWeight lag ≤ 1 := by
    unfold centerWeight
    exact div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  simp only [SlotBelow,slotPair,centerOffer,sliceFee,
    Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit,
    Nat.cast_one,inv_one,one_smul,helper,center]
  refine ⟨le_rfl,le_rfl,below_add (below_scale (by positivity) le_rfl below_units) ?_⟩
  exact below_scale (sub_nonneg.mpr le) le_rfl
    (below_add below_one (below_scale (by norm_num) le_rfl release_bound))

#print axioms centered_bound

def simpleOffer (marker rate : ℚ) : ℚ × Op := (marker,1 + rate • free)

theorem pending_bound (j lag m : ℕ) :
    SlotBelow (slotPair j lag m .pending) (simpleOffer (1/2048) (1/2048)) := by
  simp only [SlotBelow,slotPair,simpleOffer,sliceFee,
    Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit,
    Nat.cast_one,inv_one,one_smul,helper,pending]
  exact ⟨by norm_num,le_rfl,below_add below_one (below_scale (by norm_num) le_rfl below_free)⟩

theorem released_bound (j lag m a i rad : ℕ) (paid : Bool) (ok : Available rad i paid)
    (marker rate : ℚ)
    (hm : sliceFee (j+1) lag m (.released a i rad paid) ≤ marker)
    (hr : releaseRate lag (j+1+lag) (4*a+i+1) rad / (prepaid rad paid : ℚ) ≤ rate) :
    SlotBelow (slotPair j lag m (.released a i rad paid)) (simpleOffer marker rate) := by
  have pos := prepaidPos ok
  have natOne : 1 ≤ prepaid rad paid := Nat.cast_pos.mp pos
  have one : (prepaid rad paid : ℚ)⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ (by exact_mod_cast natOne : (1:ℚ) ≤ prepaid rad paid)
  refine ⟨div_nonneg (fee_nn _ _ _ _ _) pos.le,hm,?_⟩
  simp only [slotPair,simpleOffer,Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit,
    helper,released,smul_add,smul_smul]
  refine below_add ?_ ?_
  · simpa using below_scale (inv_nonneg.mpr pos.le) one below_one
  · rw [div_eq_mul_inv,mul_comm] at hr
    exact below_scale (mul_nonneg (inv_nonneg.mpr pos.le) (by unfold releaseRate; positivity)) hr below_free

#print axioms released_bound
#print axioms pending_bound
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
