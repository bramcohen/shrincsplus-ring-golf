import Uniform2754IncompleteWaveDigits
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
variable {k : Fin 3} {B d m : ℕ} {r x : Ticket} {a : Role}

def wordVal (s : List Bool) := encode s.length (fun i => s.get i)

theorem wordRead (x : Ticket) (t m : ℕ) :
    wordVal (readBits x t m) = encode m (digitsAt x t m) := by
  rw [digitsRead]
  suffices h : ∀ u : Bits m, wordVal (List.ofFn u) = encode m u from h _
  intro u
  generalize e : List.ofFn u = v
  have len : v.length = m := by rw [←e,List.length_ofFn]
  subst m
  have eq : (fun i => v.get i) = u := by
    apply List.ofFn_injective
    rw [e]
    exact List.ofFn_get v
  rw [wordVal,eq]

def endKey (a : Role) : ℕ :=
  ((size a.bits.length * a.offset + (wordVal a.bits : ℤ)) % 2049).toNat

theorem endKeyEq (pos : (snapshotRole k B d r x).offset = a.offset)
    (start : a.bits = readBits x (B+d) m) :
    (endKey a : ℤ) = (snapshotRole k B (d+m) r x).offset := by
  have h := snapDigits k B d r x m
  rw [pos] at h
  rw [endKey,start,wordRead,(readBitsOk ..).1]
  unfold Geometry.same at h
  rw [h]
  simp only [snapshotRole,Int.emod_emod]
  omega

theorem digitsFiber {z : ℕ} {t : ℤ} (start : (z : ℤ) = (snapshotRole k B d r x).offset)
    (stop : (snapshotRole k B (d+m) r x).offset = t) :
    digitsAt x (B+d) m ∈ fiber z m t.toNat := by
  have h := snapDigits k B d r x m
  rw [←start,stop] at h
  subst t
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  unfold Geometry.same size at h
  rw [mul_comm] at h
  unfold Reentry.endpoint
  apply (show Function.Injective (fun n : ℕ => (n : ℤ)) from Int.ofNat_injective)
  dsimp only
  push_cast
  simp only [snapshotRole,Int.emod_emod] at h ⊢
  omega

#print axioms endKeyEq
#print axioms digitsFiber
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
