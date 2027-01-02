import ReaderMeasureFactory2752
import ReaderMeasurePadding2752

/-! The actual free set and address injection are unchanged by matched writes.
ReaderMeasureSpace2752, The physical producer. -/
namespace Uniform2752.Reader.Prep.Measure.Factory
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000
set_option exponentiation.threshold 550
attribute [local irreducible] Bank.book unpackCoefficients

variable {D : Finset Query} {coin : Draw} {V : Type} (f : Factory D coin V)

def forward (u : Snapshot D coin) (j : Column) (d : D) : Option Query :=
  if u.retained d = none ∧ (f.address u d).val ∈ f.domain u j then
    some (f.address u d).val else none

theorem sent (u : Snapshot D coin) (j : Column) (d : D) (q : Query) :
    f.forward u j d = some q ↔ u.retained d = none ∧ q ∈ f.domain u j ∧
      (f.address u d).val = q := by
  unfold forward
  by_cases e : (f.address u d).val = q
  · subst q
    by_cases h : u.retained d = none ∧ (f.address u d).val ∈ f.domain u j <;> simp [h]
  · split <;> simp [e]

def send (i : f.direct.Index) := f.forward (f.takeRecord i.1) i.2.1

theorem protect (i : f.direct.Index) (d : D) (h : f.policy.guard.foot i.1.2.2 d) :
    f.send i d = none := by
  have e : (f.takeRecord i.1).retained d = some (i.1.2.2 d) := if_pos h
  simp [send,forward,e]

theorem fixed (i : f.direct.Index) (y : D → Ans)
    (same : ∀ d, f.send i d = none → y d = i.1.2.2 d) :
    f.takeRecord (f.direct.edit i y).1 = f.takeRecord i.1 :=
  (f.policy.record_eq (coin := coin) i.1 y
    (fun d h => (same d (f.protect i d h)).symm)).symm

def sendWith (record : (base D coin).I → Snapshot D coin)
    (i : (f.directWith record).Index) :=
  f.forward (record i.1) i.2.1

def placementWith (record : (base D coin).I → Snapshot D coin)
    (stableRecord : ∀ (i : (f.directWith record).Index) (y : D → Ans),
      (∀ d, f.sendWith record i d = none → y d = i.1.2.2 d) →
      record ((f.directWith record).edit i y).1 = record i.1) :
    Direct.Placement (f.directWith record) where
  send := f.sendWith record
  single i a b q ha hb := by
    have x := (f.sent (record i.1) i.2.1 a q).mp ha
    have y := (f.sent (record i.1) i.2.1 b q).mp hb
    exact (f.address (record i.1)).injective (Subtype.ext (x.2.2.trans y.2.2.symm))
  inside i a q h := ((f.sent (record i.1) i.2.1 a q).mp h).2.1
  stable i y same := by
    have recEq := stableRecord i y same
    change f.forward (record ((f.directWith record).edit i y).1) i.2.1 =
        f.forward (record i.1) i.2.1 ∧
      f.domain (record ((f.directWith record).edit i y).1) i.2.1 = f.domain (record i.1) i.2.1
    rw [recEq]

def placement : Direct.Placement f.direct :=
  f.placementWith f.takeRecord f.fixed

theorem kept (i : f.direct.Index) :
    Kept f.policy.hb f.policy.calls f.policy.retry f.policy.entry
      (fun d => f.placement.send i d = none) i.1.2.2 :=
  f.policy.guard.kept i.1.2.2 (f.protect i)

#print axioms sent
#print axioms protect
#print axioms fixed
#print axioms placement
#print axioms kept
end
end Uniform2752.Reader.Prep.Measure.Factory
