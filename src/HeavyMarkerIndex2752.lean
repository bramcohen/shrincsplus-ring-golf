import HeavyMarkerTrial2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (s : Source q) (k : Fin 3) (j e : ℕ) (b : Bool) (l : Timeline)
  (D : Finset (List Arc)) (n c : List Arc → ℕ)
  (N : Fin 5) (d : Fin N.val → ↥shifts) (x : Core k)

abbrev Key (q : ℕ) (l : Timeline) (N : Fin 5) := ListKey (Fin q) (endCount l) N.val
abbrev Index (q : ℕ) := (Fin q → Tape k) × Key q l N × Term q

def indexSet (S : Finset (Fin q)) : Finset (Index k l N q) :=
  Fintype.piFinset (supportSet k x S) ×ˢ
    (GuardPower.Exchange.canonical (endCount l) N.val ×ˢ MarkerTerms.terms q D n)

def validAt (u : Index k l N q) (p : Rest k q) :=
  admits s k j l d u.2.1 (Sum.elim (fun _ => x) (fun i => (u.1 i).1))
    p.1 p.2.1 (Sum.elim (fun _ => p.2.2) (fun i => (u.1 i).2)) u.2.2

def residual (u : Index k l N q) :=
  avg fun p => if validAt s k j l N d x u p then (1:ℚ) else 0

def priceAt (S : Finset (Fin q)) (u : Index k l N q) :=
  (∏ i, μ k S i (u.1 i)) * amount c u.2.2 * residual s k j l N d x u

theorem term_bound (h : Selected s k j e b D n c) (a : Fin q → Tape k) (g : Key q l N) :
    avg (readAt k (envelope k (trial s k j e b l) d g) x a) ≤
      ∑ z ∈ MarkerTerms.terms q D n, amount c z * residual s k j l N d x (a,g,z) := by
  let P := fun z (p : Rest k q) =>
    if validAt s k j l N d x (a,g,z) p then amount c z else 0
  refine le_trans (b := avg fun p => ∑ z ∈ MarkerTerms.terms q D n, P z p)
    (avgMono fun p => allow s k j e b l D n c d g (Sum.elim (fun _ => x) (fun i => (a i).1)) p.1 p.2.1
      (Sum.elim (fun _ => p.2.2) (fun i => (a i).2)) h) ?_
  rw [avg_fsum]
  refine le_of_eq (sum_congr rfl fun z _ => ?_)
  unfold residual
  rw [← avgTimes]
  simp only [P,mul_ite,mul_one,mul_zero]

end MarkerTerms

#print axioms MarkerTerms.term_bound
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
