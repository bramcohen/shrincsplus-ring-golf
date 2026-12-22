import Uniform2754OrderedPrefixContract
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

/-- Generation at which this marker becomes available, and its earliest
allowed first use. The near marker includes its additional oriented bit. -/
structure Marker where
  available : ℕ
  earliest : ℕ

def markerAt (m i generation : ℕ) : Marker :=
  ⟨generation + (if i+1 = m then 1 else 0), if i = 0 then 9 else 10⟩

def charge (r : Marker) (date : ℕ) : ℚ :=
  1 / 2 ^ min 11 (max r.earliest date - r.available)

theorem charge_nn (r : Marker) (date : ℕ) : 0 ≤ charge r date := by
  unfold charge
  positivity

def shift (a b c : ℕ) (w : ℚ) (z : Term) : Term :=
  ⟨z.i+a,z.j+b,z.ℓ+c,w*z.weight⟩

def extend (lag : ℕ) (r : Marker) (xs : List Term) : List Term :=
  xs ++ xs.map (shift 1 0 0 (charge r (lag+4))) ++
    xs.map (shift 0 1 0 (charge r (lag+8))) ++ xs.map (shift 0 0 1 (charge r (lag+12)))

def polynomial (lag : ℕ) : List Marker → List Term
  | [] => [⟨0,0,0,1⟩]
  | r::rs => extend lag r (polynomial lag rs)

theorem polynomial_legal (lag : ℕ) (rs : List Marker) :
    ∀ z ∈ polynomial lag rs, Legal rs.length z := by
  induction rs with
  | nil => simp [polynomial,Legal]
  | cons r rs ih =>
    intro z hz
    simp only [polynomial,extend,List.mem_append,List.mem_map] at hz
    rcases hz with ((h|⟨u,h,rfl⟩)|⟨u,h,rfl⟩)|⟨u,h,rfl⟩
    · exact ⟨Nat.le.step (ih z h).1,(ih z h).2⟩
    all_goals
      obtain ⟨lim,pos⟩ := ih u h
      exact ⟨by simp only [shift,List.length_cons]; omega, mul_nonneg (charge_nn _ _) pos⟩

abbrev Pay := ℕ → ℕ → ℕ → ℚ

def evaluate (xs : List Term) (F : Pay) :=
  (xs.map fun z => z.weight * F z.i z.j z.ℓ).sum

theorem evaluate_shift (xs : List Term) (F : Pay) (a b c : ℕ) (w : ℚ) :
    evaluate (xs.map (shift a b c w)) F =
      w * evaluate xs (fun i j l => F (i+a) (j+b) (l+c)) := by
  induction xs with
  | nil => simp [evaluate]
  | cons z zs ih =>
    simp only [evaluate,List.map_cons,List.sum_cons,shift,mul_add,mul_assoc] at *
    rw [ih]

/-- Direct summation over the idle, B, C and D choices, before collecting
the terms with a common census. -/
def visit (lag : ℕ) : List Marker → Pay → ℚ
  | [], F => F 0 0 0
  | r::rs, F => visit lag rs F +
      charge r (lag+4) * visit lag rs (fun i j l => F (i+1) j l) +
      charge r (lag+8) * visit lag rs (fun i j l => F i (j+1) l) +
      charge r (lag+12) * visit lag rs (fun i j l => F i j (l+1))

theorem visit_eq (lag : ℕ) (rs : List Marker) (F : Pay) :
    visit lag rs F = evaluate (polynomial lag rs) F := by
  induction rs generalizing F with
  | nil => simp [visit,evaluate,polynomial]
  | cons r rs ih =>
    have app (xs ys : List Term) : evaluate (xs ++ ys) F = evaluate xs F + evaluate ys F := by
      simp [evaluate]
    simp only [visit,ih,polynomial,extend,app,evaluate_shift,Nat.add_zero]

#print axioms polynomial_legal
#print axioms visit_eq
end OrderedPrefix
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
