import Uniform2754HighSourceScale
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
variable (k : Fin 3) {n : ℕ}

theorem markerWide (i : ℕ) (x y : Ticket) (z : Cover.Mark (Fin n)) (l : 0≤z.x) (u : z.x ≤ size z.i)
    (ht : i+1+z.i≤44) (m : matchesAt k (Event.path k x) i z y) :
    1024 < Event.width k * 2^(i+1+z.i) := by
  have small : (Sibling (Event.path k x) i).val + 1 ≤ Event.width k * 2^(i+1) := by
    have o : ((Event.path k x).site i).val < Event.width k * 2^i := by
      rw [←drawSite k _ _ (by omega : i≤44),initialPosition]
      exact (Nat.mod_le _ _).trans_lt (initialLimit k _ _)
    rw [pow_succ,←mul_assoc]
    unfold Sibling step
    cases (Event.path k x).dir i <;> simp <;> omega
  have lo := Nat.mul_le_mul_right (2^z.i) small
  rw [add_mul,one_mul,mul_assoc,←pow_add] at lo
  have smallSite : ((Event.path k y).site (i+1+z.i)).val < Event.width k * 2^(i+1+z.i) := by
    rw [←drawSite k _ _ ht,initialPosition]
    exact (Nat.mod_le _ _).trans_lt (initialLimit k _ _)
  unfold matchesAt siblingFrame FrameOf.atSite Geometry.same orient at m
  have l' : 0 ≤ size z.i := le_of_lt (size_pos _)
  have a : size z.i * (Sibling (Event.path k x) i).val + size z.i ≤
      ((Event.width k * 2^(i+1+z.i):ℕ):ℤ) := by
    unfold size
    rw [mul_comm]
    exact_mod_cast lo
  dsimp only at m
  have z0 : 0 ≤ size z.i * (Sibling (Event.path k x) i).val := mul_nonneg l' (by positivity)
  split_ifs at m <;> omega

theorem offMarker (i : ℕ) (x : Ticket) (z : Cover.Mark (Fin n))
    (l : 0≤z.x) (u : z.x ≤ size z.i) (ht : i+1+z.i≤44) :
    probability (fun y => Event.owner k y ≠ Event.owner k x ∧ matchesAt k (Event.path k x) i z y) ≤
      probability (fun y => Event.owner k y ≠ Event.owner k x) * (degreeScale k.val (i+1)/2048) := by
  by_cases h : ∃ y, matchesAt k (Event.path k x) i z y
  · obtain ⟨y,m⟩ := h
    have b := markerWide k i x y z l u ht m
    refine le_trans ?_ (scaledOff k (Nat.le_add_right _ _) ht b ((Event.path k y).site (i+1+z.i)) _)
    apply probMono
    exact fun _ h => ⟨samePoint h.2 m,h.1⟩
  have pos := probNN (fun y => Event.owner k y ≠ Event.owner k x)
  have nn : 0 ≤ degreeScale k.val (i+1) := le_trans (by norm_num : (0:ℚ)≤1) (le_max_left ..)
  apply le_trans _ (mul_nonneg pos (div_nonneg nn (by norm_num : (0:ℚ)≤2048)))
  simp [probability,Masks.ind,not_exists.mp h,avg]

theorem offAssignments (i : ℕ) (x : Ticket) (s : Finset (Fin n))
    (z : Fin n → Cover.Mark (Fin n)) (H : Fin n → Ticket → Prop)
    (untouched : ∀ a ∈ s, H a = (fun y => Event.owner k y ≠ Event.owner k x))
    (valid : ∀ a ∈ s, 0≤(z a).x ∧ (z a).x ≤ size (z a).i ∧ i+1+(z a).i ≤44) :
    probability (fun b : Bucket n => history H b ∧
      ∀ a ∈ s, matchesAt k (Event.path k x) i (z a) (b a)) ≤
      probability (history H) * (degreeScale k.val (i+1)/2048)^s.card := by
  let P := fun a => matchesAt k (Event.path k x) i (z a)
  let q := degreeScale k.val (i+1)/2048
  have each (a : Fin n) (ha : a∈s) :
      probability (fun y => H a y ∧ P a y) ≤ probability (H a) * q := by
    rw [untouched a ha]
    obtain ⟨l,u,h⟩ := valid a ha
    exact offMarker k i x (z a) l u h
  have g := historyHit s s (Subset.refl _) H P (fun _ => q) each
  rw [prod_const] at g
  refine le_trans ?_ g
  apply probMono
  exact fun b h => ⟨h.1, fun a ha => mem_filter.mpr ⟨ha,h.2 a ha⟩⟩
#print axioms offAssignments
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
