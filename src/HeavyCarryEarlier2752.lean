import HeavyCarryExclude2752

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
  {m : ℕ} (J : Finset ↥T) (names : ↥T → Fin m → Fin q)
variable {xs : List Arc} {ys : List Marker} (pos : Recovery.Positions l N f xs ys m)
  (data : Rows k j l N x f B h T S v y s d t)
  (read : Decodes k j l N f B h T J names pos)
  (blocks : ∀ z w : Fin 11, w < z → ∀ a i, pos.entry w a < pos.entry z i)
  (marked : ∀ z i, ∀ p ∈ J, ∀ w ∈ J,
    Donor.Log.pre (pos.entry z i).val (names p) = Donor.Log.pre (pos.entry z i).val (names w) →
    ∀ b : Fin 11, b < z → (h p.val.1).forced b = (h w.val.1).forced b)
include data read blocks marked

theorem earlier_set (z : Fin 11) (i : Recovery.Rank l f z) (p w : ↥T)
    (hp : p ∈ J) (hw : w ∈ J)
    (eq : Donor.Log.pre (pos.entry z i).val (names p) =
      Donor.Log.pre (pos.entry z i).val (names w)) :
    excluded pos z i ((h p.val.1).listing.names p.val.2) =
      excluded pos z i ((h w.val.1).listing.names w.val.2) := by
  have oldTrace (a : ↥T) := trace k j (h a.val.1) a.val.2 x S y
    (data.ref a.val.1) (data.supported _ a.val.1.property) (data.trial a)
  have agree (b : Fin 11) (u : Recovery.Rank l f b) (lt : pos.entry b u < pos.entry z i) :
      ordinaryName k j l N f B h p.val b u = ordinaryName k j l N f B h w.val b u :=
    (read.entry p hp b u).trans ((Donor.Log.earlier_eq eq lt).trans (read.entry w hw b u).symm)
  have same := past k j _ _ z _ _ (oldTrace p) (oldTrace w) (marked z i p hp w hw eq)
    (fun b lt u => agree b u (blocks z b lt u i))
  rw [excluded,excluded,old_eq,old_eq,same]
  apply congrArg (Meeting.initial k (h w.val.1).a (h w.val.1).r z ∪ ·)
  unfold earlier
  apply image_congr
  intro u hu
  exact agree z u (mem_filter.mp hu).2
end Carry

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Carry.earlier_set
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
