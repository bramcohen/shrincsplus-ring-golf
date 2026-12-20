import Uniform2754IncompleteTerminalWordMass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteLaw (Spec)

structure ReadsOn (a : Trace) (s : Finset (Fin n)) (f : Fin n → Trace) (b : Trace) : Prop where
  bit : ∀ j, b.mask.testBit j = true ↔ a.mask.testBit j = true ∧
    ∀ i ∈ s, (f i).mask.testBit j = true
  live : b.live = a.live + ∑ i ∈ s, (f i).live
  marks : b.marks = a.marks + ∑ i ∈ s, (f i).marks
  weight : b.weight = a.weight * ∏ i ∈ s, (f i).weight

theorem readsOn {a b : Trace} {s : Finset (Fin n)} (e : Fin s.card ≃ ↥s)
    (f : Fin n → Trace) (h : Reads a (fun i => f (e i).val) b) : ReadsOn a s f b := by
  constructor
  · intro j
    rw [h.bit]
    apply and_congr_right
    intro _
    constructor
    · intro all i hi
      simpa only [Equiv.apply_symm_apply] using all (e.symm ⟨i,hi⟩)
    exact fun all i => all _ (e i).property
  · rw [h.live,sum_subtype s (fun i => Iff.rfl)]
    exact congrArg (a.live + ·) (Equiv.sum_comp e (fun i => (f i.val).live))
  · rw [h.marks,sum_subtype s (fun i => Iff.rfl)]
    exact congrArg (a.marks + ·) (Equiv.sum_comp e (fun i => (f i.val).marks))
  rw [h.weight,prod_subtype s (fun i => Iff.rfl)]
  exact congrArg (a.weight * ·) (Equiv.prod_comp e (fun i => (f i.val).weight))

variable (S : Spec) (p : ℕ → ℚ≥0 × ℚ≥0) (b : ℕ) (paid : Bool) (K V u : Finset (Fin n))
    (j : ℕ) (x : Fin n → Choice)

def beforeNew :=
  (incoming (old (S.comp j)) (S.fee j) K.card).read (packOld K.card (oldList K x))

def recorded (σ : LabelOrder V) :=
  (histories S p b paid K.card V.card j).read (wordCode K V u x σ)

theorem beforeRead :
    ReadsOn ⟨15,0,0,S.fee j⟩ K (fun i => contribution (old (S.comp j)) false (x i))
      (beforeNew S K j x) :=
  readsOn (number K).symm _ (readOld _ _ (oldList K x))

theorem afterRead (σ : LabelOrder V) :
    ReadsOn (beforeNew S K j x) V (fun i => contribution
      (arrivals (S.comp j) p b paid (decide (i ∈ u))) (decide (i ∈ u)) (x i))
      (recorded S p b paid K V u j x σ) :=
  readsOn (labelAt V σ) _ (readNew _ _ (newList V u x σ) _)

#print axioms beforeRead
#print axioms afterRead
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
