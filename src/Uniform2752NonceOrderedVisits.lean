import Uniform2752NonceOrderedRequests

/-! Actual visits at present ranks. See NonceOrderedVisits2752. -/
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

namespace Ordered
variable {R : Table} {one : Physical.Slot → Lab → BitVec 256}
    {two : Physical.Slot → Physical.Slot → Lab → Lab → BitVec 256}
open Physical (Slot nextSlot child)
open Installed (MiddleVisit Menu)
open Installed.Supplier (Var)
variable {p : P} {a : Snapshot p} {L : Vectors} {m : Menu Var} {g : Hash} {o : Owner p} {t : Fin 6}

theorem unaryMember (vis : m.visits = (cache R L one two).examined)
    {r : Ring} (tag : Physical.kind m.active r = .unary)
    (pos : 0 < (nextSlot r).degree) (mem : r.x ∈ (lookup R L (nextSlot r)).1) :
    MiddleVisit m g r :=
  Installed.unaryVisit g vis tag ⟨r.x,mem⟩ (unary_mem R L one two _ pos ⟨r.x,mem⟩) rfl

theorem trailMembers (vis : m.visits = (cache R L one two).examined)
    (yes : R p = some a) (active : m.active p) (i : Rank p t)
    (mem : a.present o t i) (H : Ring → Word) (r : Fin 2) (s : Fin 256)
    (fit : s.val < (if r.val = 0 then 2 else 4) * owners p) (x : Alphabet)
    (dec : ∀ d : Fin 8, d.val < 7 →
      Block.decode p ⟨widen (packed p),r.val,s.val,7-d.val⟩ = some ⟨o,t,d⟩)
    (valAt : ∀ d : Fin 8, L p o t d i = eval H (trail p r s d.val) x) :
    TrailVisits p H (MiddleVisit m g) r s x := by
  intro k hk
  let d : Fin 8 := ⟨k,by omega⟩
  let a := stepPort p r s k (eval H (trail p r s k) x)
  have hit : Physical.kind m.active a = .unary :=
    (Physical.unary_iff _ _).mpr ⟨⟨p,⟨rfl,fit⟩,active⟩,by change 6-k < 7; omega,rfl,rfl⟩
  apply unaryMember vis hit (Nat.zero_lt_succ _)
  have slot : nextSlot a = ⟨widen (packed p),r.val,s.val,7-d.val⟩ := by
    change (⟨widen (packed p),r.val,s.val,6-k+1⟩ : Slot) =
      ⟨widen (packed p),r.val,s.val,7-k⟩
    rw [show 6-k+1 = 7-k by omega]
  have decoded : Block.decode p (nextSlot a) = some ⟨o,t,d⟩ := slot.symm ▸ dec d hk
  have src := presentMem L yes (s := nextSlot a) rfl decoded i mem
  rw [valAt d] at src
  exact src

#print axioms unaryMember
#print axioms trailMembers


def QuarterCoverage (a : Snapshot p) (exam : Nonces p → Prop) : Prop :=
  ∀ o (t : Fin 6) (h : 2 ≤ t.val) (i : Rank p t), a.present o t i → exam (cell o h i)

variable {H : Ring → Word} {v : Tuple p} {exam : Nonces p → Prop}
    (vis : m.visits = (cache R L one two).examined)
    (act : (cache R L one two).active p) (active : m.active p)
    (yes : R p = some a) (eq : L p = labels p H v) (cover : QuarterCoverage a exam)

include vis active yes eq cover in
theorem quarterMembers (h : 2 ≤ t.val) (i : Rank p t) (mem : a.present o t i) :
    QuarterVisits H v (MiddleVisit m g) exam (cell o h i) := by
  refine ⟨cover o t h i mem,?_⟩
  apply trailMembers vis yes active i mem H 1 (siteIndex p (qs o t h)) (qs o t h).isLt
    (project (v (cell o h i))) (fun d _ => decodeQ o h d)
  intro d
  rw [eq,labels,dif_neg (Nat.not_lt.mpr h)] <;> rfl

variable (cov : a.Covered)
include vis act active yes eq cover cov in
theorem rankMembers (i : Rank p t) (mem : a.present o t i) :
    RankVisits H v (MiddleVisit m g) exam o t i := by
  unfold RankVisits
  split
  · rename_i h
    refine ⟨?_,?_,?_⟩
    · intro b
      exact quarterMembers vis active yes eq cover
        (t := Width.child t h b) (by simp only [Width.child]; omega)
        (branchIndex h i b) (Snapshot.presentBranch h i mem b)
    · have pair := pairMember (g := g) vis act active yes cov h i mem
      rw [eq,tipValue,tipValue] at pair
      exact pair
    · have fit : (halfSite (hs o t h)).val < 2 * owners p := by
        change 2*o.val+t.val < 2 * owners p
        have bound := ownerLt o
        omega
      apply trailMembers vis yes active i mem H 0 (halfSite (hs o t h)) fit
        (project (H (pairRead o H v h i))) (decodeH o h)
      intro d
      rw [eq,labels,dif_pos h] <;> rfl
  · rename_i no
    exact quarterMembers vis active yes eq cover (Nat.le_of_not_lt no) i mem

#print axioms quarterMembers
#print axioms rankMembers


end Ordered
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
