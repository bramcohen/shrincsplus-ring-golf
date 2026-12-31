import Uniform2752LargeSweepOuter

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

open _root_.Short2755.Primary.RootGame.Alias29.Contacts

/-- Coordinate form common to A and D (age zero), O (one turn)
and X (two turns to the outer child followed by marker age). -/
def placed (p : Path) (a h site : ℕ) :=
  ∃ x ≤ 2^h, site % 2049 = ((p.site a).val * 2^h + 1024 + x) % 2049

theorem placed_marker (p : Path) (a i x : ℕ) (hx : x ≤ 2^i) :
    placed p a (i+2) (markerSite p a i x) := by
  refine ⟨(if p.dir a = false then 3 else 0) * 2^i + x,?_,?_⟩
  · rw [pow_add]
    split <;> omega
  · rw [markerSite,Nat.mod_mod,outerChild,add_assoc _ 1024 x,Nat.add_mod,
      Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod,← Nat.add_mod,pow_add]
    apply congrArg (fun v : ℕ => v % 2049)
    ring

theorem placed_shift (p : Path) (a h site : ℕ) (hs : placed p a h site)
    (b : ℕ) (le : b ≤ a) :
    placed p b (a-b+h) site := by
  obtain ⟨x,hx,eq⟩ := hs
  refine ⟨bitWord p b (a-b)*2^h+x,?_,?_⟩
  · have smallW : bitWord p b (a-b) + 1 ≤ 2^(a-b) := small _ _
    have bound := Nat.mul_le_mul_right (2^h) smallW
    rw [add_mul,one_mul] at bound
    rw [pow_add]
    omega
  · have e : (p.site a).val =
        ((p.site b).val * 2^(a-b) + bitWord p b (a-b)) % 2049 := by
      have s := position p b (a-b)
      rw [Nat.add_sub_of_le le] at s
      exact s
    have q : ((p.site a).val * 2^h + 1024) % 2049 =
        (((p.site b).val * 2^(a-b) + bitWord p b (a-b)) * 2^h + 1024) % 2049 := by
      rw [e,Nat.add_mod,Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod,← Nat.add_mod]
    rw [eq,Nat.add_mod,q,← Nat.add_mod,pow_add]
    apply congrArg (fun v : ℕ => v % 2049)
    ring

theorem placed_band (p : Path) (a h site b : ℕ) (hs : placed p a h site)
    (le : b ≤ a) (nine : a+h = b+9) :
    ∃ z, 1024 ≤ z ∧ z ≤ 1536 ∧ site % 2049 = ((p.site b).val*512+z) % 2049 := by
  have hs' := placed_shift p a h site hs b le
  rw [show a-b+h=9 by omega] at hs'
  obtain ⟨x,hx,eq⟩ := hs'
  refine ⟨1024+x,by omega,by omega,?_⟩
  rw [eq,add_assoc]
  rfl
theorem same_frame_of_placed (p : Path) (a h b g : ℕ) (d : Leg)
    (src : placed p a h d.src) (dst : placed p b g d.dst)
    (finish : d.finish = a+h) (start : d.start = b+g)
    (near : d.start ≤ a+9) (span : g ≤ 9) (live : d.live) : d.sameFrame := by
  let t := min a b
  have ta : t ≤ a := min_le_left _ _
  have tb : t ≤ b := min_le_right _ _
  have width : d.start ≤ t+9 := by unfold t; omega
  unfold Leg.live at live
  obtain ⟨x,hx,eq⟩ := placed_shift p a h _ src t ta
  obtain ⟨y,hy,eq'⟩ := placed_shift p b g _ dst t tb
  refine ⟨(p.site t).val*2^(a-t+h),x,1024+y,eq,?_,by omega,?_,by omega,?_⟩
  · rw [mul_assoc,← pow_add,show a-t+h+(d.start-d.finish)=b-t+g by omega,eq',add_assoc]
  · have u : y ≤ 2^9 := hy.trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  · exact hx.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem earlier_of_placed (p : Path) (a h b g : ℕ) (d : Leg)
    (src : placed p a h d.src) (dst : placed p b g d.dst)
    (finish : d.finish = a+h) (start : d.start = b+g)
    (span : g ≤ 9) (ne : d.delta ≠ 0) : a < b ∧ a+10 ≤ d.start :=
  d.earlier a b (by omega) (fun near =>
    same_frame_of_placed p a h b g d src dst finish start near span (d.support ne).1) ne

#print axioms earlier_of_placed
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
