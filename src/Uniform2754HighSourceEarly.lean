import Uniform2754HighSourceAssigned
import Uniform2754HighSourceRoot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
variable (k : Fin 3) {n : ℕ}

theorem noAlias (x y : Ticket) (z : Cover.Mark (Fin n)) (l : 0≤z.x) (u : z.x ≤ size z.i)
    (ht : 1+z.i≤44) (m : matchesAt k (Event.path k x) 0 z y) :
    1024 < Event.width k * 2^(1+z.i) := by
  have small : (Sibling (Event.path k x) 0).val + 1 ≤ Event.width k*2 := by
    have o : ((Event.path k x).site 0).val < Event.width k := (Event.owner k x).isLt
    unfold Sibling step
    cases (Event.path k x).dir 0 <;> simp <;> omega
  have lo := Nat.mul_le_mul_right (2^z.i) small
  rw [add_mul,one_mul,mul_assoc,←show (2:ℕ)^(1+z.i)=2*2^z.i by rw [pow_add,pow_one]] at lo
  have smallSite : ((Event.path k y).site (1+z.i)).val < Event.width k * 2^(1+z.i) := by
    rw [←drawSite k _ _ ht,initialPosition]
    exact (Nat.mod_le _ _).trans_lt (initialLimit k _ _)
  unfold matchesAt siblingFrame FrameOf.atSite Geometry.same orient at m
  have l' : 0 ≤ size z.i := le_of_lt (size_pos _)
  have a : size z.i * (Sibling (Event.path k x) 0).val + size z.i ≤
      ((Event.width k * 2^(1+z.i):ℕ):ℤ) := by
    unfold size
    rw [mul_comm]
    exact_mod_cast lo
  dsimp only at m
  rw [zero_add] at m
  have z0 : 0 ≤ size z.i * (Sibling (Event.path k x) 0).val := mul_nonneg l' (by positivity)
  split_ifs at m <;> omega

theorem firstMarker (x : Ticket) (z : Cover.Mark (Fin n)) (l : 0≤z.x) (u : z.x ≤ size z.i)
    (ht : 1+z.i≤44) :
    probability (matchesAt k (Event.path k x) 0 z) ≤ 1/2048 := by
  by_cases h : ∃ y, matchesAt k (Event.path k x) 0 z y
  · obtain ⟨y,m⟩ := h
    have b := noAlias k x y z l u ht m
    refine le_trans ?_ (earlyPoint k _ b ht ((Event.path k y).site (1+z.i)))
    exact probMono (Q:=fun w => (Event.path k w).site (1+z.i)=(Event.path k y).site (1+z.i))
      (fun _ hit => samePoint hit m)
  simp [probability,Masks.ind,not_exists.mp h,avg]
#print axioms firstMarker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
