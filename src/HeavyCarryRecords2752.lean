import HeavyCarryCover2752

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

namespace Paid
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (k : Fin 3) (j : ℕ)

namespace Carry
open _root_.Uniform2752.Spill (hits)

open Recovery
variable (l : Timeline) (N : Fin 5) (x : Core k)
variable (f : Setting) (B : Finset (Index k l N q)) (h : ↥B → Reference q k j l f)
  (T : Finset (↥B × Orders l f))
variable (S : Finset (Fin q)) (v : Data) (y : History l f)
  (s : Source q) (d : Fin N.val → ↥shifts) (t : ↥T → Trials (Fin q))

open Donor
open _root_.Uniform2752.Heavy.Middle.Contact (bits)
variable {X C : Type} [Fintype X] [DecidableEq X]
  (sch : Codes.Scheme X C) (E : X → X → Prop) (b : X → ℚ) (e : X → X → ℚ)
  (R : Finset X) (P : ↥T → C → Prop) (cs : List C) (near : Bool)

inductive Schedule : Prop where
  | build {M : Type} {A : Finset X} {xs : List Arc} {ys : List Marker}
      (sites : Codes.collect sch E cs = some A) (dis : Disjoint A R)
      (r : RecordProcess M (Fin q) X E b e R A)
      (names : ↥T → Fin r.n → Fin q)
      (pos : Recovery.Positions l N f xs ys r.n)
      (read : Decodes k j l N f B h T (Codes.passing univ P cs) names pos)
      (tested : (Fin r.n → Fin q) → Fin q → Bool)
      (covers : Covers k j l N x f B h T S y t r (Codes.passing univ P cs) names near tested)

theorem recorded (data : Rows k j l N x f B h T S v y s d t)
    (live : (Codes.passing univ P cs).Nonempty)
    (planOk : Schedule k j l N x f B h T S y t sch E b e R P cs near) :
    Codes.Recorded sch E b e R
      (bits (plan v k l f) * ((1/2:ℚ)^near.toNat / 2^(lengthRead l f (Reference.word k x) y)))
      univ P (tapeMass k l N f B S T) (Fin q) cs := by
  cases planOk with
  | build sites dis r names pos read tested covers =>
    exact ⟨_,sites,dis,_,r,estimate k j l N x f B h T S v y s d t r _ names near tested
      data live pos read covers⟩
end Carry

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Carry.recorded
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
