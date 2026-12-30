import Uniform2752LargeSweepOrdinary
import Alias29ContactsEnvelope
import Alias29ContactsRepair

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.PhysicalRanks (regions shifts)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000

/-- The six noncentral offsets of a terminal guard witness. -/
def guardOffset (g : ℕ) : Prop :=
  g = 512 ∨ g = 513 ∨ g = 1024 ∨ g = 1025 ∨ g = 1536 ∨ g = 1537

/-- The last root retains only the marker opposite to its target bit. -/
def retainedTip (b : Bool) (i x : ℕ) : Prop :=
  x ≤ 2^i ∧ (i = 0 → x = (!b).toNat)

private theorem tip_residue {a b : ℕ} (ha : a < 4098) (hb : b < 2049)
    (ne : a ≠ b) (wrap : a ≠ b + 2049) : ¬ a ≡ b [MOD 2049] := by
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt hb]
  by_cases h : a < 2049
  · rwa [Nat.mod_eq_of_lt h]
  rw [Nat.mod_eq_sub_mod (by omega : 2049 ≤ a),Nat.mod_eq_of_lt (by omega : a-2049 < 2049)]
  omega

theorem tip_gap (b : Bool) {n r g c x : ℕ}
    (hi : n ≤ 128) (smallR : r < n) (bit : c < 2) (offset : g = 0 ∨ guardOffset g)
    (hx : x ≤ n) (last : n = 1 → x = (!b).toNat) :
    ¬ (b.toNat * n * 2 + r * 2 + g * 2 + c) ≡
      ((if b = false then 3 else 0) * n + 1024 + x) [MOD 2049] := by
  apply tip_residue
  all_goals rcases offset with h|h|h|h|h|h|h <;> cases b <;>
    simp only [Bool.toNat_false,Bool.toNat_true,Bool.not_true,Bool.not_false,
      if_true,Bool.true_eq_false,if_false,zero_mul,one_mul] at * <;> omega

theorem protected_tip_miss (p : Path) {a i x src g : ℕ} (date : a + 1 + i = 44)
    (late : 36 ≤ a) (tip : retainedTip (p.dir a) i x) (offset : g = 0 ∨ guardOffset g)
    (hs : src ≡ (p.site 44).val + g [MOD 2049]) :
    ¬ (fiber src 1 (markerSite p a i x)).Nonempty := by
  rintro ⟨b,hb⟩
  have stepEq : (p.site (a+1)).val ≡ 2*(p.site a).val + (p.dir a).toNat [MOD 2049] := by
    rw [p.follows]
    change ((_ % 2049) % 2049) = _
    rw [Nat.mod_mod]
  have pos : (p.site 44).val ≡
      (p.site (a+1)).val * 2^i + encode i (read p (a+1) i) [MOD 2049] := by
    have e := position p (a+1) i
    rw [date] at e
    unfold Nat.ModEq
    rw [e,Nat.mod_mod]
  have source := hs.trans ((pos.trans ((stepEq.mul_right (2^i)).add_right
    (encode i (read p (a+1) i)))).add_right g)
  have child : outerChild p a ≡
      4*(p.site a).val + (if p.dir a = false then 3 else 0) [MOD 2049] := Nat.mod_mod _ _
  have edge : src * 2 + encode 1 b ≡ outerChild p a * 2^i + 1024 + x [MOD 2049] :=
    (mem_filter.mp hb).2
  have direct := ((source.mul_right 2).add_right (encode 1 b)).symm.trans
    (edge.trans (((child.mul_right (2^i)).add_right 1024).add_right x))
  apply tip_gap (p.dir a) (n := 2^i) (r := encode i (read p (a+1) i))
    (c := encode 1 b) (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show i ≤ 7 by omega))
    (small _ _) (small _ _) offset tip.1
  · intro one
    apply tip.2
    by_contra nonzero
    have h : 2 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ i by omega)
    omega
  · apply Nat.ModEq.add_left_cancel' (4*(p.site a).val*2^i)
    ring_nf at direct ⊢
    exact direct

theorem guard_tip_miss (p : Path) {a i x src g : ℕ} (date : a + 1 + i = 44)
    (late : 36 ≤ a) (tip : retainedTip (p.dir a) i x) (offset : guardOffset g)
    (hs : src ≡ (p.site 44).val + g [MOD 2049]) :
    ¬ (fiber src 1 (markerSite p a i x)).Nonempty :=
  protected_tip_miss p date late tip (Or.inr offset) hs

/-- Guards have no positive correction to later contacts when only
retained tips can occur at the final date. -/
theorem guard_terminal_zero (p : Path) (d : Leg) (finish : d.finish = 44)
    (start : d.start ≤ 45)
    (source : ∃ g, guardOffset g ∧ d.src ≡ (p.site 44).val + g [MOD 2049])
    (target : d.start = 45 → ∃ a i x, 36 ≤ a ∧ a + 1 + i = 44 ∧
      retainedTip (p.dir a) i x ∧ d.dst = markerSite p a i x) :
    d.delta = 0 := by
  by_contra nz
  obtain ⟨live,_,hit⟩ := d.support nz
  obtain ⟨g,off,hs⟩ := source
  obtain ⟨a,i,x,late,date,tip,hd⟩ := target (by omega)
  rw [show d.start-d.finish = 1 by omega,hd] at hit
  exact guard_tip_miss p date late tip off hs hit

theorem region_offset {s x : Site} (mem : s ∈ regions x) :
    ∃ g, guardOffset g ∧ s.val ≡ x.val + g [MOD 2049] := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp mem
  refine ⟨d.val,?_,?_⟩
  · simp only [shifts,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold guardOffset <;> norm_num
  · rw [Fin.val_add]
    exact Nat.mod_mod _ _

private theorem short_mod (a : ℕ) (h : a < 4098) :
    a % 2049 = a ∨ a % 2049 + 2049 = a := by
  by_cases e : a < 2049
  · exact Or.inl (Nat.mod_eq_of_lt e)
  right
  rw [Nat.mod_eq_sub_mod (by omega : 2049 ≤ a),Nat.mod_eq_of_lt (by omega : a-2049 < 2049)]
  omega

theorem other_parent {s y : Site} {b c : Bool} (ne : s ≠ y)
    (equal : step s c = step y b) :
    s.val = (y.val + 1024 + b.toNat) % 2049 := by
  have diff : s.val ≠ y.val := fun h => ne (Fin.ext h)
  have e : (2*s.val+c.toNat)%2049 = (2*y.val+b.toNat)%2049 := congrArg Fin.val equal
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have hc : c.toNat ≤ 1 := by cases c <;> decide
  have u := short_mod (2*s.val+c.toNat) (by omega)
  have v := short_mod (2*y.val+b.toNat) (by omega)
  have w := short_mod (y.val+1024+b.toNat) (by omega)
  omega

theorem last_marker {H : Type} (p : Tapes H) (w : Path) (y : Site)
    (site : y.val = outerChild w 43)
    (join : Joined p 1 45 y) (miss : ¬Visited p 45 y) :
    ∃ x, retainedTip (w.dir 43) 0 x ∧ ∃ h, (p.pos h 45).val = markerSite w 43 0 x := by
  let b := !(w.dir 43)
  refine ⟨b.toNat,⟨by cases b <;> decide,fun _ => rfl⟩,?_⟩
  change ∀ c, Visited p 46 (step y c) ∨ Sent p 45 (step y c) at join
  rw [markerSite,pow_zero,mul_one,← site]
  rcases join b with v|⟨h,e⟩
  · obtain ⟨h,eq⟩ := v
    change p.pos h (45+1) = step y b at eq
    rw [p.follows h 45] at eq
    exact ⟨h,other_parent (fun e => miss ⟨h,e⟩) eq⟩
  · exact ⟨h,other_parent (fun e => miss ⟨h,e⟩) e⟩

#print axioms guard_tip_miss
#print axioms guard_terminal_zero
#print axioms region_offset
#print axioms last_marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
