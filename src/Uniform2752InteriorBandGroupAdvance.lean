import Uniform2752InteriorBandPositiveResponse
import Uniform2752InteriorBandScalarRow
import Uniform2752InteriorBandEntryRow
import Uniform2752InteriorBandOrdinaryCheck

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Finset Uniform2752InteriorBandValue Uniform2752InteriorBandTargets Boundary
open scoped Classical
set_option autoImplicit false
noncomputable section

set_option maxHeartbeats 1000000

section
variable {X : Type} {p : Inputs} {b : ℕ} {B : BlockIn} {fi : FlagIn}

theorem side_bound {W : QFlags} (ok : Positive.flags W) (f n : ℕ) (m side : Bool) :
    component m (qat ((qlookup W ((2*f+side.toNat)%8)).getD []) n) ≤
      component m (readSide (children W f).1 (children W f).2 n side) := by
  cases side with
  | false => exact le_rfl
  | true =>
    have h := children_nonneg ok f n true
    cases e : qlookup W ((2*f+1)%8) with
    | none =>
      rw [show true.toNat = 1 from rfl,e]
      change component m (0,0) ≤ _
      cases m
      · exact h.1
      exact h.2
    | some v => simp [readSide,children,e]

def Inputs.flagsAt (p : Inputs) (b d : ℕ) :=
  if d = 0 then (p.stateAt b).1 else carried (p.stateAt b).2 d

theorem follows {W : QFlags} (ok : Positive.flags W) (f : ℕ) (a : ℕ → X → Address)
    (x : X) (side : Bool) (m : Bool)
    (ch : p.flagsAt (b+1) (a (b+1) x).change = W)
    (fl : (a (b+1) x).flag = (2*f+side.toNat)%8) :
    continuation p a m (b+1) x ≤ scale (b+1) (a (b+1) x).count * component m
      (readSide (children W f).1 (children W f).2 (index (b+1) (a (b+1) x).count) side) := by
  unfold continuation Inputs.responseAt
  apply mul_le_mul_of_nonneg_left _ (by unfold scale; positivity)
  unfold Inputs.flagsAt at ch
  simp only [Inputs.vector,ch,fl]
  exact side_bound ok _ _ _ _
end

variable {X : Type} [Fintype X] {p : Inputs} {b : ℕ} {B : BlockIn} {fi : FlagIn}

def bucket (a : ℕ → X → Address) (b : ℕ) (x : X) := index (b+1) (a (b+1) x).count

def sideCost (a : ℕ → X → Address) (b : ℕ) (side : X → Bool) (w : X → ℚ)
    (mark : X → Prop) (j : ℕ) (m t : Bool) :=
  ∑ x with bucket a b x = j ∧ decide (mark x) = m ∧ side x = t,
    w x * scale (b+1) (a (b+1) x).count

def sidePair (a : ℕ → X → Address) (b : ℕ) (side : X → Bool) (w : X → ℚ)
    (mark : X → Prop) (j : ℕ) (m : Bool) : Pair :=
  ⟨sideCost a b side w mark j m false,sideCost a b side w mark j m true⟩

theorem group_advance {phys : PhysicalRow} (fit : EntryFit p.den p.blocks phys)
    (hb : b < 11) (atB : p.blocks[10-b]? = some B) (hf : fi ∈ B.flags)
    {mode : ℕ} {op : Op} (stored : (mode,op) ∈ (0,fi.plain)::fi.locals)
    {W : QFlags} (ok : Positive.flags W) (c : ℕ) (a : ℕ → X → Address)
    (side : X → Bool) (w : X → ℚ) (mark : X → Prop) (nn : ∀ x, 0 ≤ w x)
    (cost : ∀ j m, (sidePair a b side w mark j m).Below (phys b fi.f mode (index b c) j m))
    (link : ∀ x, w x ≠ 0 → p.flagsAt (b+1) (a (b+1) x).change = W ∧
      (a (b+1) x).flag = (2*fi.f+(side x).toNat)%8) :
    Advances p a b c w mark (qadvance op W fi.f) := by
  let es := op.getD (index b c) []
  let H := univ.image (bucket a b) ∪ (es.map Entry.h).toFinset
  let dest : X → H := fun x => ⟨bucket a b x,mem_union_left _ (mem_image_of_mem _ (mem_univ x))⟩
  refine entry_row fit hb atB hf stored W ok (index b c) H ?_ dest side
    (fun x => scale (b+1) (a (b+1) x).count) w mark a nn ?_ ?_
  · intro t ht
    exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩))
  · intro j m
    simpa only [grouped,Step.pair,Step.cost,dest,Subtype.ext_iff,sidePair,sideCost] using
      cost j.val m
  intro x live m
  exact follows ok fi.f a x (side x) m (link x live).1 (link x live).2

end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
