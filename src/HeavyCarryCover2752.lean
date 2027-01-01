import HeavyCarryRun2752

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
variable {M X : Type} [Fintype X] [DecidableEq X] {E : X → X → Prop}
  {b : X → ℚ} {e : X → X → ℚ} {R A : Finset X}
  (r : RecordProcess M (Fin q) X E b e R A) (J : Finset ↥T)
  (names : ↥T → Fin r.n → Fin q) (near : Bool)

variable (tested : (Fin r.n → Fin q) → Fin q → Bool)

structure Covered (g : Fin r.n → Fin q) where
  step : ∀ i, Target.Owners.Cover k S i (tested g i)
    (imageAt k l N f B T J names g i) (charges (events r) r.s g i)
  row : ↥T
  member : row ∈ J
  eq : names row = g
  reads : ∀ z a, ∀ i ∈ localBits z (l z) (f z) (Reference.word k x z) (y z) a,
    time z i ∈ (step ((h row.val.1).listing.names row.val.2 z a)).U
  bonus : near = true → ∃ i s, s ∈ (step i).U ∧
    Near k (unpack q (t row)).1 (unpack q (t row)).2 l f
      ((h row.val.1).listing.names row.val.2) i s

abbrev Covers := ∀ g ∈ J.image names,
  Covered k j l N x f B h T S y t r J names near tested g

theorem estimate (data : Rows k j l N x f B h T S v y s d t)
    (live : J.Nonempty) {xs : List Arc} {ys : List Marker}
    (pos : Recovery.Positions l N f xs ys r.n)
    (read : Decodes k j l N f B h T J names pos)
    (C : Covers k j l N x f B h T S y t r J names near tested) :
    ∑ i ∈ J, tapeMass k l N f B S T i ≤ r.total *
      (bits (plan v k l f) * ((1/2:ℚ)^near.toNat / 2^(lengthRead l f (Reference.word k x) y))) := by
  obtain ⟨p,_⟩ := live
  refine with_near k x S r v l f (Reference.word k x) y near (data.trial p).ok J names
    (tapes k l N f B T) (tapeMass k l N f B S T) (imageAt k l N f B T J names)
    (hit k l N f B T J names) (grouped k j l N x f B h T J names pos data.known read S)
    tested (fun g _ => supported k j l N x f B h T S v y s d t J names data g) (fun g hg => (C g hg).step) ?_
  intro g hg
  let c := C g hg
  refine ⟨(h c.row.val.1).listing.names c.row.val.2,?_,?_⟩
  · intro z a i hi
    exact c.reads z a i hi
  intro hn
  obtain ⟨i,u,hu,off⟩ := c.bonus hn
  exact ⟨_,_,i,u,hu,(data.trial c.row).observed,off⟩
end Carry

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Carry.estimate
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
