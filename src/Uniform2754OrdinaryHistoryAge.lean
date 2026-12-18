import Uniform2754OrdinaryHistoryDrawPrecise
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

/-- Time t is the ticket's actual site depth. Prepayment stays on the
    release until the start of the next ticket. -/
def ageRate (b t : ℕ) : Status → ℚ
  | .pending => 1 / 2048
  | .centered => siteRate (t-4*b)
  | .released a i r m =>
    let n := t-(4*a+i+1)
    (firstCharge r n n:ℚ) / 2048 / prepaid r m

theorem pendingCap {u t b : ℕ} (hu : Width u) (l : 29 ≤ t) (r : t ≤ 44) :
    startPin u b t .pending ≤ 1/2048 := by
  have k : ∀ j : Fin 16, (ceiling (u*2^(29+j.val))-2^(29+j.val)/2049)*2048 ≤
      2^(29+j.val)*(u-1) := by
    rcases hu with rfl|rfl|rfl <;> decide +kernel
  obtain ⟨j,h⟩ : ∃ j : Fin 16, t=29+j.val := ⟨⟨t-29,by omega⟩,by simp;omega⟩
  subst t
  have v : 0<u-1 := by rcases hu with rfl|rfl|rfl <;> decide
  rw [startPin,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast k j

theorem startAge {u b i j : ℕ} (hu : Width u) (l : 28 ≤ i) (r : i < 36)
    (small : j ≤ 8) (v : Status) :
    startCost u b i j v ≤ ageRate b (i+1+j) v := by
  cases v with
  | pending => exact pendingCap (b:=b) hu (by omega) (by omega)
  | centered => exact le_rfl
  | released a d rad m =>
    rw [startCost,ageRate]
    split
    · positivity
    rename_i h
    rw [startPin]
    exact div_le_div_of_nonneg_right (firstBound (by omega) le_rfl le_rfl) (by positivity)

theorem ageZero {a i r b t : ℕ} {m : Bool} (h : t < 4*a+i+1+minimumAge r) :
    ageRate b t (.released a i r m) = 0 := by
  have : 8 ≤ minimumAge r := by unfold minimumAge;split_ifs <;> decide
  simp [ageRate,firstCharge,show t-(4*a+i+1) < minimumAge r by omega]

theorem ageMature {a i r b t : ℕ} {m : Bool} (h : 4*a+i+1+11 ≤ t) :
    ageRate b t (.released a i r m) = 1/2048/(prepaid r m:ℚ) := by
  have : minimumAge r ≤ 10 := by unfold minimumAge;split_ifs <;> decide
  have u : minimumAge r ≤ t-(4*a+i+1) := by omega
  simp [ageRate,firstCharge,not_lt.mpr u,max_eq_left u,show 11-(t-(4*a+i+1))=0 by omega]

theorem feeMono {M N : ℚ} (h : M ≤ N) (i j : ℕ) (D : Finset ℤ) (y : Bool) :
    fee i j D M y ≤ fee i j D N y := by
  unfold fee
  split
  · split <;> exact mul_le_mul_of_nonneg_right h (by positivity)
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem chainMono {M N : ℚ} (h : M ≤ N) (i j : ℕ) (D : Finset ℤ)
    (o : Option Wide.Ticket) (y : Bool) : chain i j D M o y ≤ chain i j D N o y := by
  cases o with
  | none => exact feeMono h _ _ _ _
  | some t => exact feeMono (feeMono h _ _ _ _) _ _ _ _

theorem raiseInput {X : Type} {p : X → Path} {w : Path} {S : Finset X}
    {v : Status} {A B : Bool → ℚ} (e : Input p w S v A) (h : ∀ i,A i ≤ B i) :
    Input p w S v B where
  basic := e.basic
  low := fun i => (e.low i).trans (h i)
  start := e.start
  runs := fun r a b => (e.runs r a b).trans
    (mul_le_mul_of_nonneg_left (h _) (by unfold bits8;positivity))
  guard := fun y hy => (e.guard y hy).trans (h _)
  marks := fun z hz => (e.marks z hz).trans (mul_le_mul_of_nonneg_right (h _) (by positivity))

#print axioms startAge
#print axioms ageZero
#print axioms ageMature
#print axioms raiseInput
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
