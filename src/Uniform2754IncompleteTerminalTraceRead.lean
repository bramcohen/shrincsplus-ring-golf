import Uniform2754IncompleteTerminalPack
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
variable {X Y : Type} {m : ℕ}

def contribution (D : Outcomes X) (tag : Bool) (x : X) : Trace :=
  ⟨D.mask x,(D.stays x).toNat,tag.toNat,D.weight x⟩

structure Reads (a : Trace) (f : Fin m → Trace) (b : Trace) : Prop where
  bit : ∀ j, b.mask.testBit j = true ↔ a.mask.testBit j = true ∧
    ∀ i, (f i).mask.testBit j = true
  live : b.live = a.live + ∑ i, (f i).live
  marks : b.marks = a.marks + ∑ i, (f i).marks
  weight : b.weight = a.weight * ∏ i, (f i).weight

theorem Reads.empty (a : Trace) (f : Fin 0 → Trace) : Reads a f a := by
  constructor <;> simp

theorem Reads.step {a b : Trace} {f : Fin (m+1) → Trace}
    (h : Reads a (fun i : Fin m => f i.succ) b)
    (D : Outcomes X) (tag : Bool) (x : X) (eq : f 0 = contribution D tag x) :
    Reads a f (b.extend D tag x) := by
  constructor
  · intro j
    simp only [Trace.extend,Nat.testBit_and,Bool.and_eq_true,h.bit,Fin.forall_fin_succ,
      eq,contribution]
    tauto
  · simp only [Trace.extend,h.live,Fin.sum_univ_succ,eq,contribution]
    omega
  · simp only [Trace.extend,h.marks,Fin.sum_univ_succ,eq,contribution]
    omega
  simp only [Trace.extend,h.weight,Fin.prod_univ_succ,eq,contribution]
  ac_rfl

theorem readOld (D : Outcomes X) (fee : ℚ≥0) (x : Fin m → X) :
    Reads ⟨15,0,0,fee⟩ (fun i => contribution D false (x i))
      ((incoming D fee m).read (packOld m x)) := by
  induction m with
  | zero => exact Reads.empty _ _
  | succ m ih =>
    exact Reads.step (f:=fun i => contribution D false (x i))
      (ih (fun i => x i.succ)) D false (x 0) rfl

theorem readNew (A : FamilyOf Y) (D : Bool → Outcomes X) (x : Fin m → Bool × X) (y : Y) :
    Reads (A.read y) (fun i => contribution (D (x i).1) (x i).1 (x i).2)
      ((appendNew A D m).read (packNew m x y)) := by
  induction m with
  | zero => exact Reads.empty _ _
  | succ m ih =>
    exact Reads.step (f:=fun i => contribution (D (x i).1) (x i).1 (x i).2)
      (ih (fun i => x i.succ)) _ _ _ rfl

#print axioms readOld
#print axioms readNew
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
