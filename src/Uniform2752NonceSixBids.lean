import Uniform2752ReaderFee
import Uniform2752ReaderBalance

/-! NonceSixBids2752. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Outer.Joint.ExtMeter Outer.Joint.ExtMeterB
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
variable {sz : Sizes} {K : Type}
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix

open Outer.Joint.ExtMeterB.Seed
namespace SixBids

def row : Fin 14 → Fin 14
  | 0 | 6 | 7 => 7
  | 1 | 2 | 8 | 9 | 10 => 9
  | 3 | 4 | 5 => 4
  | i => i

theorem rows : ∀ i : Fin 14,
    row i ∈ ({11,7,9,4,12,13} : Finset (Fin 14)) ∧
    (actionTable2752 i).k = (actionTable2752 (row i)).k ∧
    (actionTable2752 i).fee ≤ (actionTable2752 (row i)).fee ∧
    physicalCap i ≤ physicalCap (row i) := by
  decide +kernel

def promote (a : Bid) : Bid := ⟨row a.row,true,a.target⟩

structure Improves (a b : Bid) : Prop where
  ticks : a.rate.k = b.rate.k
  fee : a.rate.fee ≤ b.rate.fee
  target : a.target = b.target
  before : FitsRow a.row a.target
  after : FitsRow b.row b.target

theorem promote_ok {a : Bid} (h : FitsRow a.row a.target) : Improves a (promote a) := by
  obtain ⟨_,tk,fee,cap⟩ := rows a.row
  refine ⟨?_,?_,rfl,h,?_⟩
  · rw [a.ticks,(promote a).ticks]
    exact tk
  · change a.rate.fee ≤ (actionTable2752 (row a.row)).fee
    unfold Bid.rate
    dsimp only
    split
    · exact fee
    · exact (actionTable2752_valid (row a.row)).1
  · exact le_trans h (mul_le_mul_of_nonneg_left cap (by positivity))

theorem quiet (i : Fin 14) : Improves (silentBid i) (silentBid i) :=
  ⟨rfl,le_rfl,rfl,FitsRow.empty i,FitsRow.empty i⟩

def shrink (p : Desk sz) : Desk sz :=
  {p with bid := fun es q => promote (p.bid es q)}

theorem same_panel (p : Desk sz) : (shrink p).panel = p.panel := rfl

theorem six (p : Desk sz) (es : List (Entry sz)) (q : Query) :
    ((shrink p).bid es q).row ∈ ({11,7,9,4,12,13} : Finset (Fin 14)) :=
  (rows (p.bid es q).row).1

theorem priced {p : Desk sz} (h : Priced p.quote) : Priced (shrink p).quote :=
  fun es rel q => (promote_ok (a := p.quote es rel q) (h es rel q)).after

def Better (a b : Proposal sz K) : Prop := ∀ es rel q, Improves (a es rel q) (b es rel q)

theorem seed {p : Desk sz} (h : Priced p.quote) :
    Better (seedBid p.quote) (seedBid (shrink p).quote) := by
  intro es rel q
  unfold seedBid
  split
  · exact quiet 6
  · exact promote_ok (a := p.quote (Panel.strip es) rel q) (h _ _ _)

#print axioms rows
#print axioms promote_ok
#print axioms quiet
#print axioms same_panel
#print axioms six
#print axioms priced
#print axioms seed
end SixBids
end
end Uniform2754.Compiler.Tape.ReaderService
