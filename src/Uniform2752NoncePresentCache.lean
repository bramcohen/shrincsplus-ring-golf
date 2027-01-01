import Uniform2752NonceOverlayTable

/-! NonceOverlayCache2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open Physical (Slot child)
open Installed (MiddleVisit Menu)
open Installed.Supplier (Var Cache)
namespace Ordered

def PresentEq (R : Table) (L M : Vectors) : Prop :=
  ∀ (p : P) (r : Snapshot p), R p = some r → ∀ o u k i, r.present o u i →
    L p o u k i = M p o u k i

variable {R : Table} {L M : Vectors}

theorem PresentEq.lookup_eq (e : PresentEq R L M)
    (covered : ∀ p (r : Snapshot p), R p = some r → r.Covered) :
    lookup R L = lookup R M := by
  funext s
  by_cases hit : ∃ p : P, s.p = widen (packed p)
  · obtain ⟨p,pos⟩ := hit
    rw [lookupAt R L pos,lookupAt R M pos]
    cases h : R p with
    | none => rfl
    | some r =>
      exact observeEq (covered p r h) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun o t k i mem => e p r h o t k i (mem_filter.mp mem).2) s
  · rw [lookup,lookup,dif_neg hit,dif_neg hit]

theorem PresentEq.link (e : PresentEq R L M) {s t : Slot} {x y : Lab}
    (left : linkedPair R L s t x y) : linkedPair R M s t x y := by
  obtain ⟨p,r,o,u,h,i,yes,ls,lt,mem,lx,ly⟩ := left
  have tip (b : Bool) : Width.tip (L p) o u h i b = Width.tip (M p) o u h i b :=
    e p r yes o (Width.child u h b) 7 (branchIndex h i b) (Snapshot.presentBranch h i mem b)
  exact ⟨p,r,o,u,h,i,yes,ls,lt,mem,(congrArg wireLabel (tip false)).symm.trans lx,
    (congrArg wireLabel (tip true)).symm.trans ly⟩

theorem PresentEq.cache_eq (e : PresentEq R L M)
    (covered : ∀ p (r : Snapshot p), R p = some r → r.Covered)
    (one : Slot → Lab → BitVec 256) (two : Slot → Slot → Lab → Lab → BitVec 256) :
    cache R L one two = cache R M one two := by
  have rev : PresentEq R M L := fun p r yes o u k i mem => (e p r yes o u k i mem).symm
  have links : linkedPair R L = linkedPair R M := by
    funext s t x y
    exact propext ⟨e.link,rev.link⟩
  unfold cache
  rw [e.lookup_eq covered,links]

#print axioms PresentEq.lookup_eq
#print axioms PresentEq.link
#print axioms PresentEq.cache_eq
end Ordered
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
