import HeavyCarryKnown2752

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

  (read : Decodes k j l N f B h T J names pos)
open NearArc

def Placement :=
  (∀ p ∈ J, (h p.val.1).forced = fun _ => ∅) ∨
  ∃ (u : Fin 11) (a : Pick xs ys),
    (∀ z : Fin 11, u < z → ∀ i, pos.marker a < pos.entry z i) ∧
    ∀ p ∈ J, (h p.val.1).forced = singletonAt (names p (pos.marker a)) u

variable (pl : Placement k j l N f B h T J names pos)
include pl in
theorem past_forced (z : Fin 11) (i : Recovery.Rank l f z) (p : ↥T) (hp : p ∈ J)
    (w : ↥T) (hw : w ∈ J)
    (eq : Donor.Log.pre (pos.entry z i).val (names p) =
      Donor.Log.pre (pos.entry z i).val (names w))
    (b : Fin 11) (lt : b < z) : (h p.val.1).forced b = (h w.val.1).forced b := by
  rcases pl with empty | ⟨u,a,earlier,all⟩
  · rw [empty p hp,empty w hw]
  rw [all p hp,all w hw]
  by_cases e : b = u
  · subst b
    rw [Donor.Log.earlier_eq eq (earlier z lt i)]
  simp [singletonAt,e]

include pl in
theorem same_forced (p : ↥T) (hp : p ∈ J) (w : ↥T) (hw : w ∈ J) (eq : names p = names w) :
    (h p.val.1).forced = (h w.val.1).forced := by
  rcases pl with empty | ⟨u,a,_,all⟩
  · rw [empty p hp,empty w hw]
  rw [all p hp,all w hw,eq]
end Carry

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Carry.past_forced
#print axioms MarkerTerms.Paid.Carry.same_forced
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
