import HeavyRunPeak2752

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

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
namespace Book
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (W : Book X) (k : Fin 3) (l : Timeline) (N : Fin 5) (x : Core k)
  (f free : Setting) (B : Finset (Index k l N q))
  (h : ↥B → Reference q k W.layout.first.val l f) (T : Finset (↥B × Orders l f))
  (S : Finset (Fin q)) (v : Data) (y : History l f)
  (s : Source q) (d : Fin N.val → ↥shifts) (t : ↥T → Trials (Fin q))

variable (b : X → ℚ) (R : Finset X) (near : Bool)

open Paid.Recovery
open Paid.Carry
open Visits
variable (A : Finset X) {m : ℕ} (J : Finset ↥T) (names : ↥T → Fin m → Fin q)
  (u : Log.Budget W.allowedEdge b W.edge R A (J.image names))
  (tested : (Fin m → Fin q) → Fin q → Bool)
  (release : ↥T → Fin m → ℕ) (start : ↥T → Fin q → ℕ)
namespace Run
variable (data : Rows k W.layout.first.val l N x f B h T S v y s d t)
variable {xs : List Arc} {ys : List Marker} (pos : Positions l N f xs ys m)
  (read : Decodes k W.layout.first.val l N f B h T J names pos)
  (mark : Option (Fin m))
variable (slots : Slots W k l N f B h T y t b R near A J names u pos mark)
variable (sorted : Monotone u.date) (w : Fin m) (p a : ↥T) (hp : p ∈ J) (ha : a ∈ J)
  (pre : Log.pre w.val (names p) = Log.pre w.val (names a))

include slots read sorted hp ha pre in
theorem later_names (z : Fin 11) (old : 4*z.val+4 ≤ u.date w)
    (i : Fin ((l z).count.val - compulsory (f z)) ⊕ Fin (compulsory (f z))) :
    (h p.val.1).listing.names p.val.2 z (.inr i) =
      (h a.val.1).listing.names a.val.2 z (.inr i) := by
  have lt (j : Fin m) (b : Fin 4) (e : u.date j = time z b) : j < w := by
    apply lt_of_not_ge
    intro ge
    have le := sorted ge
    unfold time at e
    omega
  rcases i with i|i
  · exact (read.entry p hp z i).trans ((Log.earlier_eq pre
      (lt _ _ (slots.ordinary z i))).trans (read.entry a ha z i).symm)
  obtain ⟨j,mj,ej,dj⟩ := slots.forced p hp z i
  obtain ⟨r,mr,er,_⟩ := slots.forced a ha z i
  have eq := Option.some.inj (mj.symm.trans mr)
  subst r
  exact ej.symm.trans ((Log.earlier_eq pre (lt _ _ dj)).trans er)

include data slots read sorted hp ha pre in
theorem completed (z : Fin 11) (old : 4*z.val+4 ≤ u.date w) :
    (h p.val.1).listing.names p.val.2 z = (h a.val.1).listing.names a.val.2 z := by
  have tr (r : ↥T) := trace k W.layout.first.val (h r.val.1) r.val.2 x S y
    (data.ref r.val.1) (data.supported _ r.val.1.property) (data.trial r)
  have step (block : Fin 11) (le : 4*block.val+4 ≤ u.date w)
      (home : Meeting.initial k (h p.val.1).a (h p.val.1).r block =
        Meeting.initial k (h a.val.1).a (h a.val.1).r block) :
      (h p.val.1).listing.names p.val.2 block = (h a.val.1).listing.names a.val.2 block := by
    apply Function.Embedding.ext
    rintro (i|i)
    · exact same_order ((h p.val.1).count_eq block).1.symm ((h a.val.1).count_eq block).1.symm home i
    exact later_names W k l N f B h T y t b R near A J names u pos read mark slots
      sorted w p a hp ha pre block le i
  apply step z old
  suffices ∀ r : ℕ, ∀ hr : r < 11, r ≤ z.val →
      Meeting.initial k (h p.val.1).a (h p.val.1).r ⟨r,hr⟩ =
      Meeting.initial k (h a.val.1).a (h a.val.1).r ⟨r,hr⟩ from this _ z.isLt le_rfl
  intro r
  induction r with
  | zero => exact fun _ _ => (tr p).start.trans (tr a).start.symm
  | succ r ih =>
    intro hr le
    let j : Fin 11 := ⟨r,by omega⟩
    have eq := step j (by change 4*r+4 ≤ _; omega) (ih j.isLt (by omega))
    ext i
    rw [(tr p).step j ⟨r+1,hr⟩ rfl i,(tr a).step j ⟨r+1,hr⟩ rfl i,eq]
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.later_names
#print axioms MarkerTerms.Menus.Book.Run.completed
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
