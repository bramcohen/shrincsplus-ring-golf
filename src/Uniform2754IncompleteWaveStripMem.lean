import Uniform2754IncompleteWaveStripMass
import Uniform2754IncompleteWaveEndpointKey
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
variable {k : Fin 3} {B d m base N : ℕ} {r x : Ticket} {w : Role}

theorem stripMem (hi : B+d+m ≤ 46)
    (start : ∃ z : Fin N, Geometry.same (snapshotRole k B d r x).offset (↑(base+z.val : ℕ)))
    (last : snapshotRole k B (d+m) r x = w) :
    stripMenu base N d m w (snapshotRole k B d r x) := by
  obtain ⟨z,hz⟩ := start
  have eq : (snapshotRole k B d r x).offset = ((base+z.val : ℕ) : ℤ) % 2049 := by
    simpa only [Geometry.same,snapshotRole,Int.emod_emod] using hz
  have e : (↑((base+z.val) % 2049 : ℕ) : ℤ) = (snapshotRole k B d r x).offset := by
    simp only [eq,Int.natCast_emod,Nat.cast_ofNat]
  have h := (mem_filter.mp (digitsFiber e (congrArg Role.offset last))).2
  refine ⟨(z,digitsAt x (B+d) m),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · change Reentry.endpoint (base+z.val) m _ = w.offset.toNat
    unfold Reentry.endpoint at h ⊢
    rw [Nat.add_mod, Nat.mul_mod] at h ⊢
    simpa only [Nat.mod_mod] using h
  have tail : w.bits = readBits x (B+d+m) (46-(B+d+m)) := by
    rw [←last]
    simp only [snapshotRole,Nat.add_assoc]
  rw [stripRole,←digitsRead,tail,←eq]
  simp only [snapshotRole]
  rw [show 46-(B+d)=m+(46-(B+d+m)) by omega,splitRead]

#print axioms stripMem
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
