import Alias29ContactsFrontier
import Uniform2752InteriorBandClassCapacity

/-! A blocking witness in the outer frame gives an occupied
ordinary interval at the same age and coordinate. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Grid
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset Columns.Fanout
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem to_segment {i : Fin 8} {j : Fin 129} (ok : j.val ≤ 2^i.val)
    {z : ℤ} (lo : 0 ≤ z) (hi : z < 256)
    (h : FrameOf.covers i.val (j.val : ℤ) 8 z) :
    z.toNat ∈ Grid.segment (i,j) := by
  obtain ⟨_,_,a,b⟩ := coordinates i j ok
  rw [Grid.segment,cells,mem_Ico,b,a]
  unfold FrameOf.covers at h
  fin_cases i <;> norm_num [Geometry.size] at h ⊢ <;> omega

variable {H : Type} (f : FrameOf) (p : Tapes H) (t : ℕ)

def present (k : Key) := valid k ∧ ∃ a, f.marker p (t+2) k.1.val k.2.val a

theorem witness {z : ℤ} (lo : 0 ≤ z) (hi : z < 256) (h : f.blocked p (t+2) 8 z) :
    ∃ k : Key, present f p t k ∧ z.toNat ∈ Grid.segment k := by
  obtain ⟨i,lt,x,a,m,c⟩ := h
  have low := m.1
  have high := m.2.1
  unfold Geometry.size at high
  have w : x.toNat ≤ 2^i := by exact_mod_cast (show (x.toNat : ℤ) ≤ 2^i by omega)
  have e : 2^i ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ 7 by omega)
  let j : Fin 129 := ⟨x.toNat,by omega⟩
  let u : Fin 8 := ⟨i,lt⟩
  have cast : (j.val : ℤ) = x := Int.toNat_of_nonneg low
  refine ⟨(u,j),⟨w,a,?_⟩,to_segment w lo hi ?_⟩
  · change f.marker p (t+2) i j.val a
    rw [cast]
    exact m
  rw [cast]
  exact c

#print axioms witness
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Grid
