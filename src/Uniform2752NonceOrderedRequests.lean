import Uniform2752NonceColumnRanks
import Uniform2752NonceVisitMembers

/-! Ordered request membership. See NonceOrderedRanks2752. -/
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
variable (R : Table) (L : Vectors)
def linkedPair (s t : Slot) (x y : Lab) : Prop :=
  ∃ (p : P) (r : Snapshot p) (o : Owner p) (u : Fin 6) (h : u.val < 2) (i : Rank p u),
    R p = some r ∧
    s = ⟨widen (packed p),1,2*(2*o.val+u.val),0⟩ ∧
    t = ⟨widen (packed p),1,2*(2*o.val+u.val)+1,0⟩ ∧
    r.present o u i ∧ wireLabel (Width.tip (L p) o u h i false) = x ∧
    wireLabel (Width.tip (L p) o u h i true) = y

variable (one : Slot → Lab → BitVec 256) (two : Slot → Slot → Lab → Lab → BitVec 256)

def cache : Cache where
  success p := ∃ r, R p = some r
  labels s := (lookup R L s).1
  chosen s := (lookup R L s).2
  unary s := if 0 < s.degree then (lookup R L s).1.attach else []
  binary s t := ((lookup R L s).1.attach.product (lookup R L t).1.attach).filter fun a =>
    decide (linkedPair R L s t a.1.val a.2.val)
  readOne := one
  readPair := two

/-- The excluded labels in an ordered cache form a finite set of size at most 24. -/
theorem excluded_card (j : Var) :
    ∃ E : Finset Lab, (E : Set Lab) = (cache R L one two).excluded j ∧ E.card ≤ 24 := by
  let c := cache R L one two
  change ∃ E : Finset Lab, (E : Set Lab) = c.excluded j ∧ E.card ≤ 24
  cases j with
  | none =>
      refine ⟨∅, ?_, by simp⟩
      ext x
      simp [Cache.excluded]
  | some s =>
      by_cases valid : c.valid s.val
      · let E := (c.labels s.val).toFinset.erase (c.value (some s))
        refine ⟨E, ?_, ?_⟩
        · ext x
          simp [E, Cache.excluded, valid, and_comm]
        · have hv := valid
          obtain ⟨_, a, ha, hm⟩ := hv
          have chosen : c.value (some s) ∈ (c.labels s.val).toFinset := by
            simp [Cache.value, valid, ha, hm]
          have size : (c.labels s.val).toFinset.card ≤ 25 :=
            (List.toFinset_card_le _).trans (lookup_length_le R L s.val)
          simpa only [E, Finset.card_erase_of_mem chosen] using Nat.sub_le_sub_right size 1
      · refine ⟨∅, ?_, by simp⟩
        ext x
        simp [Cache.excluded, valid]

theorem unary_mem (s : Slot) (pos : 0 < s.degree) (x : (cache R L one two).Idx s) :
    x ∈ (cache R L one two).unary s := by
  simp [cache,pos]

theorem binary_iff (s t : Slot)
    (x : (cache R L one two).Idx s) (y : (cache R L one two).Idx t) :
    (x,y) ∈ (cache R L one two).binary s t ↔ linkedPair R L s t x.val y.val := by
  simp [cache,List.mem_product]

variable {R L one two} {p : P} {a : Snapshot p} {m : Menu Var} {g : Hash}
    {o : Owner p} {t : Fin 6}

theorem isSelected (act : (cache R L one two).active p) (yes : R p = some a)
    (cov : a.Covered) {s : Slot} (pos : s.p = widen (packed p))
    {c : Block.Column p} (dec : Block.decode p s = some c) :
    ((cache R L one two).selected s).isSome := by
  have ok : Installed.Supplier.VariableSlot s := by
    by_contra hn
    rw [Block.decode,if_neg hn] at dec
    contradiction
  have valid : (cache R L one two).valid s :=
    ⟨⟨p,pos,act⟩,chosenMem L yes cov pos dec⟩
  rw [Cache.selected,dif_pos ok,if_pos valid]
  rfl

theorem pairMember (vis : m.visits = (cache R L one two).examined)
    (act : (cache R L one two).active p) (active : m.active p)
    (yes : R p = some a) (cov : a.Covered) (h : t.val < 2) (i : Rank p t)
    (mem : a.present o t i) :
    MiddleVisit m g (joinPacket p (hs o t h)
      (Width.tip (L p) o t h i false) (Width.tip (L p) o t h i true)) := by
  let x := Width.tip (L p) o t h i false
  let y := Width.tip (L p) o t h i true
  let r := joinPacket p (hs o t h) x y
  have tag : Physical.kind m.active r = .half := by
    apply (Physical.half_iff _ _).mpr
    refine ⟨⟨p,⟨rfl,?_⟩,active⟩,rfl,rfl,rfl⟩
    change 2*o.val+t.val < 2*owners p
    have bound := ownerLt o
    omega
  have dec (b : Bool) : Block.decode p (child r b) = some ⟨o,Width.child t h b,7⟩ :=
    decodeChild h x y b
  have keep (b : Bool) :
      wireLabel (Width.tip (L p) o t h i b) ∈ (lookup R L (child r b)).1 :=
    presentMem L yes rfl (dec b) (branchIndex h i b)
      (Snapshot.presentBranch h i mem b)
  have pick (b : Bool) : ((cache R L one two).selected (child r b)).isSome :=
    isSelected act yes cov rfl (dec b)
  let u : (cache R L one two).Idx (child r false) := ⟨r.x,keep false⟩
  let v : (cache R L one two).Idx (child r true) := ⟨r.y,keep true⟩
  have linked : linkedPair R L (child r false) (child r true) u.val v.val := by
    exact ⟨p,a,o,t,h,i,yes,rfl,rfl,mem,rfl,rfl⟩
  exact Installed.pairVisit g vis tag u v ⟨pick false,pick true⟩
    ((binary_iff R L one two _ _ u v).mpr linked) rfl rfl

#print axioms unary_mem
#print axioms excluded_card
#print axioms binary_iff
#print axioms isSelected
#print axioms pairMember
end Ordered


end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
