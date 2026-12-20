import Uniform2754IncompleteWaveFilter
import Uniform2754IncompleteTerminalWordFee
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
namespace EarlyCut
open Terminal
open _root_.Uniform2754.IncompleteLaw (Spec)
variable {X Y : Type}

structure Below (x y : Trace) : Prop where
  mask : x.mask = y.mask
  live : x.live = y.live
  marks : x.marks = y.marks
  weight : x.weight ≤ y.weight

theorem Below.atState {x y : Trace} (h : Below x y) (M I R : ℕ) :
    x.atState M I R ≤ y.atState M I R := by
  simp only [Trace.atState,h.mask,h.live,h.marks]
  split
  · exact h.weight
  exact le_rfl

theorem belowNew (A : FamilyOf Y) (p : ℕ → ℚ≥0) (sel : ℕ → Bool)
    (n : ℕ) (z : Tagged Choice Y n) :
    Below ((appendNew A (arrivals p (filterPrice sel) 0 false) n).read z)
      ((appendNew A (arrivals p (filterPrice every) 0 false) n).read z) := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,le_rfl⟩
  | succ n ih =>
    change (Σ _ : Bool, Choice × Tagged Choice Y n) at z
    obtain ⟨tag,u,z⟩ := z
    have h := ih z
    have le : (arrivals p (filterPrice sel) 0 false tag).weight u ≤
        (arrivals p (filterPrice every) 0 false tag).weight u := by
      unfold arrivals outcomes filterPrice every
      simp only [if_true]
      split_ifs <;> simp
    simp only [appendNew,FamilyOf.tagged,FamilyOf.more,Trace.extend]
    exact ⟨congrArg (fun m => m &&& _) h.mask,congrArg (fun i => i + _) h.live,
      congrArg (fun i => i + _) h.marks,mul_le_mul' h.weight le⟩

theorem sameItems (A : FamilyOf Y) (p : ℕ → ℚ≥0) (sel : ℕ → Bool) (n : ℕ) :
    (appendNew A (arrivals p (filterPrice sel) 0 false) n).items =
      (appendNew A (arrivals p (filterPrice every) 0 false) n).items := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [appendNew,FamilyOf.tagged,FamilyOf.more,ih]
    rfl

#print axioms belowNew
#print axioms sameItems
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
