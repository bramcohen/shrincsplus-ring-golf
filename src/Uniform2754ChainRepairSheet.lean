import Uniform2754ChainRepairPlain
import Uniform2754ChainRepairPart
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


namespace Coins

structure Sheet (n : ℕ) where
  A : Finset (Fin n)
  Y : Wide.Repair.Offer (Fin n)
  T : Finset (Fin n)

def front (p : Roles n) : Sheet n := ⟨p.A,p.ys.1,rest p⟩
def back (p : Roles n) : Sheet n := ⟨p.D,p.ys.2,p.T⟩

namespace Sheet
variable (x : Sheet n)
def support := x.T ∪ (x.A ∪ marksOf x.Y)
def fee (s q z : ℕ) := Wide.Repair.quote s q z x.A.card x.Y

def playLine (s q z : ℕ) (K : Option (Finset (Fin n))) (E : ℕ → ℕ → ℚ) (v : DrawRanks n) :=
  ∑ r∈(menu q z s v x.A x.Y).filter (fun r => ∀ k,K=some k → k=first r),
    floorCost s x.Y r x.T * terminalFee x.T (final r) E

def fare (s q z : ℕ) (K : Option (Finset (Fin n))) (E : ℕ → ℕ → ℚ) :=
  avg (x.playLine s q z K E) * x.fee s q z

theorem positive (s q z : ℕ) : 0≤x.fee s q z := quoteZero _ _ _ _ _
end Sheet

def fixed (q z n s : ℕ) (E O : ℕ → ℕ → ℚ) :=
  ∀ U K : Finset (Fin n),∀ R : Finset (Sheet n),(∀ x∈R,x.support=U) →
    (∑ x∈R,x.fare s q z (some K) E) ≤ terminalFee U K O

def looseStart (q z n s : ℕ) (E : ℕ → ℕ → ℚ) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ R : Finset (Sheet n),(∀ x∈R,x.support=U) →
    (∑ x∈R,x.fare s q z none E) ≤ C U.card * U.card.factorial

theorem splitOrder (p : Roles n) (q z : ℕ) (E : ℕ → ℕ → ℚ) :
    avg (ordinaryCharge q z 28 E p) =
    avg (fun v => ∑ r∈menu q z 28 v p.A p.ys.1,
      floorCost 28 p.ys.1 r (rest p) * avg (fun w => endsHere q z E p w (some (final r)))) := by
  rw [splitAvg]
  apply congrArg avg
  funext v
  simp only [ordinaryCharge,if_true,part28,endsHere,part32]
  have h := avgLinear (menu q z 28 v p.A p.ys.1)
    (fun r w => floorCost 28 p.ys.1 r (rest p) *
      endsHere q z E p w (some (final r)))
  simp only [Return.avgMultiple,endsHere] at h
  exact h

theorem fromBoth {p r : Roles n} (f : front p=front r) (b : back p=back r) : p=r := by
  rcases p with ⟨⟨_,_⟩,_,_,_⟩
  rcases r with ⟨⟨_,_⟩,_,_,_⟩
  simp only [front,back,Sheet.mk.injEq] at f b
  obtain ⟨rfl,rfl,_⟩ := f
  obtain ⟨rfl,rfl,rfl⟩ := b
  rfl
#print axioms splitOrder
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

