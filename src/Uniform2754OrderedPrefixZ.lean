import Uniform2754CompleteDegreeGrid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

namespace OrderedPrefix

/-- Each remaining ordinary owner can take one of the three live side lanes. -/
def nextABC (T : Rolling.Table) (p : Rolling.Census) :=
  T (bump .a p) + T (bump .b p) + T (bump .c p)

def assignABC : ℕ → Rolling.Table → Rolling.Table
  | 0, T => T
  | f+1, T => assignABC f (nextABC T)

/-- The center and D counts have already been fixed. B and C may have
distinguished markers, which are added before reading the grid. -/
def addOwners (p q : Rolling.Census) : Rolling.Census :=
  ⟨p.centers,p.a+q.a,p.b+q.b,p.c+q.c,p.d⟩

def restrictABC (T : Rolling.Table) (p q : Rolling.Census) :=
  if q.centers = 0 ∧ q.d = 0 then T (addOwners p q) else 0

theorem rise_restrict (T : Rolling.Table) (p : Rolling.Census) :
    rise (restrictABC T p) = restrictABC (nextABC T) p := by
  funext q
  by_cases h : q.centers = 0 ∧ q.d = 0
  · simp [rise,occupiedStates,restrictABC,nextABC,addOwners,bump,takeBit,h.1,h.2,
      Nat.add_left_comm,Nat.add_assoc,add_assoc]
  · simp [rise,occupiedStates,restrictABC,bump,takeBit,h]

theorem assign_eq (f : ℕ) (T : Rolling.Table) (p : Rolling.Census) :
    assignABC f T p = degreeRate f (restrictABC T p) := by
  induction f generalizing T with
  | zero => simp [assignABC,degreeRate,restrictABC,addOwners]
  | succ f ih => rw [assignABC,degreeRate,ih,rise_restrict]

def sliceABC (f : ℕ) :=
  (level f).filter fun q => q.centers = 0 ∧ q.d = 0

theorem assign_sum (f : ℕ) (T : Rolling.Table) (p : Rolling.Census) :
    assignABC f T p = ∑ q ∈ sliceABC f, levelWeight f q * T (addOwners p q) := by
  rw [assign_eq,degreeSum,sliceABC,sum_filter]
  simp only [restrictABC,mul_ite,mul_zero]

def start (k i j y : ℕ) : Rolling.Census := ⟨k,0,i,j,y⟩

/-- The third argument f counts the non-marker assignments to lanes A, B and C.
The corresponding total of those three lanes is f+i+j. -/
def Z (T : Grid) (k f y i j : ℕ) :=
  ∑ q ∈ sliceABC f, (i+q.b).descFactorial i * (j+q.c).descFactorial j *
    T (addOwners (start k i j y) q)

private theorem shiftFac (i b : ℕ) :
    b.factorial * (i+b).descFactorial i = (i+b).factorial := by
  simpa using Nat.factorial_mul_descFactorial (show i ≤ i+b by omega)

theorem ownerScale (k i j y : ℕ) (q : Rolling.Census) (h : q.centers = 0 ∧ q.d = 0) :
    Colors.scale (addOwners (start k i j y) q) =
      divisor q * y.factorial * (i+q.b).descFactorial i * (j+q.c).descFactorial j := by
  simp only [divisor,Colors.scale,addOwners,start,h.1,h.2,Nat.factorial_zero,zero_add,
    one_mul,mul_one]
  rw [←shiftFac i q.b,←shiftFac j q.c]
  ring

theorem assign_cap {n s Q : ℕ} {L : ℕ → Rolling.Step} {T : ℕ → Grid}
    (hs : s ≤ 36) (four : s%4 = 0)
    (steps : Steps n s L (fun d => rationalGrid Q (T d)))
    (k f y i j : ℕ) (fits : k+f+y+i+j ≤ n) :
    assignABC f (rawTable s L) (start k i j y) ≤
      (f.factorial : ℚ) * y.factorial * Z (T s) k f y i j / Q := by
  rw [assign_sum,Z,Nat.cast_sum,mul_sum,sum_div]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨mem,zero⟩ := mem_filter.mp hq
  have total := (memLevel _ _).mp mem
  have bound : (addOwners (start k i j y) q).load ≤ n := by
    simp only [Rolling.Census.load,addOwners,start] at total ⊢
    omega
  have h := steps.cap s le_rfl hs four _ bound
  have pos : 0 < (divisor q : ℚ) := by exact_mod_cast divisor_pos q
  unfold rawTable
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
    (by unfold levelWeight; positivity)).trans_eq ?_
  rw [ownerScale k i j y q zero]
  simp only [levelWeight,rationalGrid,Nat.cast_mul]
  field_simp

#print axioms assign_cap
end OrderedPrefix
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
