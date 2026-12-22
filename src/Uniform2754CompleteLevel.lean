import Uniform2754CompleteCurve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

def level (k : ℕ) := (censusesUpTo k).toFinset.filter fun p => p.load=k

theorem memLevel (p : Rolling.Census) (k : ℕ) : p ∈ level k ↔ p.load = k := by
  exact ⟨fun h => (mem_filter.mp h).2,fun h =>
    mem_filter.mpr ⟨List.mem_toFinset.mpr (memCensuses h.le),h⟩⟩

def amount (p : Rolling.Census) : Lane → ℕ
  | .none => 0
  | .centered => p.centers
  | .a => p.a
  | .b => p.b
  | .c => p.c
  | .d => p.d

theorem totalAmount (p : Rolling.Census) : ∑ l ∈ occupiedStates, amount p l = p.load := by
  simp [occupiedStates,amount,Rolling.Census.load]
  omega

def divisor (p : Rolling.Census) := p.centers.factorial * Colors.scale p

theorem divisor_pos (p : Rolling.Census) : 0 < divisor p := by
  unfold divisor Colors.scale
  positivity

theorem divisor_bump (p : Rolling.Census) (l : Lane) (h : l ∈ occupiedStates) :
    divisor (bump l p) = amount (bump l p) l * divisor p := by
  cases l <;> simp [occupiedStates,divisor,Colors.scale,bump,takeBit,amount,
    Nat.one_add,Nat.factorial_succ] at h ⊢ <;> ring

theorem bumpInj (l : Lane) : Function.Injective (bump l) := by
  rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ eq
  simpa [bump] using eq

def lower (l : Lane) (p : Rolling.Census) : Rolling.Census :=
  ⟨p.centers-takeBit (l=.centered),p.a-takeBit (l=.a),p.b-takeBit (l=.b),
    p.c-takeBit (l=.c),p.d-takeBit (l=.d)⟩

theorem fromLevel {p : Rolling.Census} {k : ℕ} (hp : p ∈ level (k+1))
    {l : Lane} (hl : l ∈ occupiedStates) (ne : amount p l ≠ 0) :
    p ∈ (level k).image (bump l) := by
  have e : bump l (lower l p) = p := by
    cases p
    cases l <;> simp [lower,bump,takeBit,amount] at ne ⊢ <;> omega
  refine mem_image.mpr ⟨lower l p,(memLevel _ _).mpr ?_,e⟩
  exact Nat.succ.inj ((bumped _ l hl).symm.trans
    ((congrArg Rolling.Census.load e).trans ((memLevel _ _).mp hp)))

#print axioms divisor_bump
#print axioms fromLevel

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
