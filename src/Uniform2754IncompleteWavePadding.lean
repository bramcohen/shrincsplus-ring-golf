import Uniform2754IncompleteWaveRewind
import Uniform2754IncompleteWavePathPoint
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
variable {k : Fin 3} {B d m : ℕ} {a w : Role}

def padded (k : Fin 3) (B d m : ℕ) (a w : Role) :=
  B+d+m ≤ 46 ∧ ∃ r x, snapshotRole k B d r x = a ∧ snapshotRole k B (d+m) r x = w

theorem padSplit (h : padded k B d m a w) :
    (a.bits.take m).length = m ∧ a.bits = a.bits.take m ++ w.bits := by
  obtain ⟨hi,r,x,rfl,rfl⟩ := h
  simp only [snapshotRole,←Nat.add_assoc B d m]
  have eq := splitRead x (B+d) m (46-(B+d+m))
  rw [show m+(46-(B+d+m))=46-(B+d) by omega] at eq
  rw [eq]
  have take := List.take_left (l₁ := readBits x (B+d) m) (l₂ := readBits x (B+d+m) (46-(B+d+m)))
  rw [(readBitsOk ..).1] at take
  rw [take,(readBitsOk ..).1]
  exact ⟨rfl,rfl⟩

theorem padUnique {v : Role} (a1 : padded k B d m a w) (v1 : padded k B d m v w)
    (eq : a.bits.take m = v.bits.take m) : a = v := by
  have bitsEq := (padSplit a1).2.trans ((congrArg (fun z => z ++ w.bits) eq).trans (padSplit v1).2.symm)
  obtain ⟨hi,r,x,rfl,rfl⟩ := a1
  obtain ⟨_,s,y,rfl,last⟩ := v1
  have turns : readBits y (B+d) m = readBits x (B+d) m := by
    have take (u : Ticket) : (snapshotRole k B d r u).bits.take m = readBits u (B+d) m := by
      change (readBits u (B+d) (46-(B+d))).take m = _
      rw [show 46-(B+d)=m+(46-(B+d+m)) by omega,splitRead]
      simpa only [(readBitsOk ..).1] using List.take_left
        (l₁ := readBits u (B+d) m) (l₂ := readBits u (B+d+m) (46-(B+d+m)))
    exact (take y).symm.trans (eq.symm.trans (take x))
  have off := snapshotRewind turns (congrArg Role.offset last)
  exact congrArg₂ (Role.mk d) off.symm bitsEq

theorem paddingLe (D : Finset Role) (h : ∀ a ∈ D, padded k B d m a w) :
    ∑ a ∈ D, roleMass a ≤ roleMass w := by
  let f := fun a : Role => a.bits.take m
  have inj : Set.InjOn f ↑D := fun a ha v hv e => padUnique (h a ha) (h v hv) e
  have sub : D.image f ⊆ words m := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact wordsMem (padSplit (h a ha)).1
  have u := (sum_le_sum_of_subset_of_nonneg sub (f:=fun z => (1:ℚ)/2^z.length)
    (fun _ _ _ => by positivity)).trans (wordsSum m)
  rw [sum_image inj] at u
  have e := mul_le_mul_of_nonneg_right u (show 0 ≤ roleMass w by unfold roleMass; positivity)
  rw [one_mul,sum_mul] at e
  refine le_trans (le_of_eq (sum_congr rfl ?_)) e
  intro a ha
  have len := congrArg List.length (padSplit (h a ha)).2
  rw [List.length_append] at len
  simp only [roleMass,f,len,pow_add,one_div,mul_inv_rev,mul_comm]

#print axioms paddingLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
