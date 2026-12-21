import Uniform2754OrderedQualifierSite
import Uniform2754OrderedDisjoint
import Uniform2754ChainRepairPhysicalPiece

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
open Contacts Finset Batch Paired Return.OrbitBill
open OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

variable (k : Fin 3) (n : ℕ)

def dateCost (d : ℕ) : ℚ :=
  avg (fun y : Ticket => probability (fun b : Bucket n =>
    Event.regular k b y ∧ tooManyAt k y n d b))

def dateRate (d : ℕ) : ℚ := (n.choose 29 : ℚ) * qualifierRate k d ^ 29 *
  (if d = 12 then 1 / 2^25 else 1)

/-- The early cut still requires the terminal estimate, averaged over the target. -/
def Terminal12 : Prop := dateCost k n 12 ≤ dateRate k n 12

theorem date_bound (h : Terminal12 k n) (d : ℕ) (hi : d ≤ 44) :
    dateCost k n d ≤ dateRate k n d := by
  by_cases eq : d = 12
  · subst d
    exact h
  unfold dateRate dateCost
  rw [if_neg eq,mul_one]
  refine le_trans (avgMono (g := fun _ : Ticket => (n.choose 29 : ℚ) * qualifierRate k d ^ 29) ?_) ?_
  · intro y
    exact le_trans (probMono fun _ he => he.2) (tail_bound k y n d hi)
  exact le_of_eq (avgConst _)

private theorem avg_dates {A : Type} [Fintype A] (s : Finset ℕ) (f : A → ℕ → ℚ) :
    avg (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, avg (fun a => f a i) := by
  unfold avg
  rw [sum_comm,sum_div]

theorem physical_bound (s : CellSet) (dates : Finset ℕ)
    (hi : ∀ d ∈ dates, d ≤ 44) (early : Terminal12 k n) :
    (∑ z ∈ s, clipCost k n z.1 z.2 dates) ≤
      Load.unitCap k * ∑ d ∈ dates, dateRate k n d := by
  have h := jointCost k (n := n) s (fun _ y b => overflow k dates y b)
  refine le_trans (le_of_eq h) (mul_le_mul_of_nonneg_left ?_ (Load.capPos k))
  refine le_trans ?_ (sum_le_sum fun d hd => date_bound k n early d (hi d hd))
  unfold dateCost
  rw [← avg_dates]
  apply avgMono
  intro y
  refine bucketUnion _ dates (fun d b => Event.regular k b y ∧ tooManyAt k y n d b)
    _ ?_ (fun _ _ => le_rfl)
  rintro b ⟨z,_,hp,d,hd,large⟩
  exact ⟨d,hd,hp.1.1.1,large⟩

#print axioms date_bound
#print axioms physical_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
