import Uniform2752LargeFirstCharge
import Mathlib.Data.Finset.Prod

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Donor

abbrev Tips := Finset (ℕ × ℕ)

def combine (A B : Finset Tips) : Finset Tips :=
  (A ×ˢ B).image fun u => u.1 ∪ u.2

def branches : ℕ → ℕ → ℕ → Finset Tips
  | 0, _, _ => ∅
  | h+1, i, x =>
    combine (insert {(i,x)} (branches h (i+1) (2*x)))
      (insert {(i,x+1)} (branches h (i+1) (2*x+1)))

variable {q : ℕ}

def found (p : Tapes (Fin q)) (w : Path) (s : ℕ) (u : ℕ × ℕ) :=
  occupied p (s+2+u.1) (markerSite w s u.1 u.2)

theorem next_site (w : Path) (s i x : ℕ) (y : Site)
    (atY : y.val = (outerChild w s * 2^i+x)%2049) (b : Bool) :
    (step y b).val = (outerChild w s * 2^(i+1)+(2*x+b.toNat))%2049 := by
  change (2*y.val+b.toNat)%2049 = _
  rw [atY,Nat.add_mod,Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod,← Nat.add_mod,pow_succ]
  congr 1
  ring

theorem edge_marker (w : Path) (s i x : ℕ) (y u : Site)
    (atY : y.val = (outerChild w s * 2^i+x)%2049) (b c : Bool)
    (ne : u ≠ y) (e : step u c = step y b) :
    u.val = markerSite w s i (x+b.toNat) := by
  rw [other_parent ne e,atY,markerSite,add_assoc _ 1024,Nat.mod_add_mod]
  congr 1
  omega

theorem tree_cover (p : Tapes (Fin q)) (w : Path) (s h i x : ℕ) (y : Site)
    (atY : y.val = (outerChild w s * 2^i+x)%2049)
    (join : Joined p h (s+2+i) y) (miss : ¬Visited p (s+2+i) y) :
    ∃ A ∈ branches h i x, ∀ u ∈ A, found p w s u := by
  induction h generalizing i x y with
  | zero =>
    change Visited p (s+2+i) y at join
    exact (miss join).elim
  | succ h ih =>
    change ∀ b, Joined p h (s+2+i+1) (step y b) ∨ Sent p (s+2+i) (step y b) at join
    have half (b : Bool) :
        ∃ A ∈ insert {(i,x+b.toNat)} (branches h (i+1) (2*x+b.toNat)),
          ∀ u ∈ A, found p w s u := by
      by_cases hit : ∃ l c, step (p.pos l (s+2+i)) c = step y b
      · obtain ⟨l,c,e⟩ := hit
        refine ⟨_,mem_insert_self _ _,fun u hu => ?_⟩
        rw [mem_singleton.mp hu]
        exact ⟨l,edge_marker w s i x y _ atY b c (fun e => miss ⟨l,e⟩) e⟩
      have j : Joined p h (s+2+i+1) (step y b) := by
        rcases join b with j|⟨l,e⟩
        · exact j
        exact (hit ⟨l,_,e⟩).elim
      have v : ¬Visited p (s+2+i+1) (step y b) := by
        rintro ⟨l,e⟩
        rw [p.follows] at e
        exact hit ⟨l,_,e⟩
      obtain ⟨A,ha,f⟩ := ih (i+1) _ _ (next_site w s i x y atY b) j v
      exact ⟨A,mem_insert_of_mem ha,f⟩
    obtain ⟨A,ha,f⟩ := half false
    obtain ⟨B,hb,g⟩ := half true
    rw [branches]
    refine ⟨A ∪ B,mem_image.mpr ⟨(A,B),mem_product.mpr ⟨ha,hb⟩,rfl⟩,?_⟩
    exact fun u hu => (mem_union.mp hu).elim (f u) (g u)

end Refresh

namespace Refresh

/-- The horizontal interval of a subtree at each deeper level. -/
def inside (h i x : ℕ) (u : ℕ × ℕ) : Prop :=
  i ≤ u.1 ∧ u.1 < i+h ∧ x*2^(u.1-i) ≤ u.2 ∧ u.2 ≤ (x+1)*2^(u.1-i)

theorem child_inside {h i x : ℕ} {u : ℕ × ℕ} {b : ℕ} (hb : b ≤ 1)
    (hu : inside h (i+1) (2*x+b) u) : inside (h+1) i x u := by
  obtain ⟨le,lt,lo,hi⟩ := hu
  have bound := Nat.mul_le_mul_right (2^(u.1-(i+1))) hb
  unfold inside
  rw [show u.1-i = u.1-(i+1)+1 by omega,pow_succ]
  ring_nf at lo hi bound ⊢
  omega

theorem branches_inside {h i x : ℕ} {A : Tips} (ha : A ∈ branches h i x)
    {u : ℕ × ℕ} (hu : u ∈ A) : inside h i x u := by
  induction h generalizing i x A with
  | zero => simp [branches] at ha
  | succ h ih =>
    rw [branches] at ha
    obtain ⟨⟨L,R⟩,mem,rfl⟩ := mem_image.mp ha
    obtain ⟨l,r⟩ := mem_product.mp mem
    rcases mem_union.mp hu with a|a
    · rcases mem_insert.mp l with e|z
      · change L = _ at e
        change u ∈ L at a
        rw [e,mem_singleton] at a
        subst u
        simp [inside]
      exact child_inside (b := 0) (by decide) (ih z a)
    · rcases mem_insert.mp r with e|z
      · change R = _ at e
        change u ∈ R at a
        rw [e,mem_singleton] at a
        subst u
        simp [inside]
      exact child_inside (b := 1) (by decide) (ih z a)

end Refresh

namespace Refresh
open Contacts Donor

def complete (w : Path) (s : ℕ) : Finset Tips :=
  if s = 43 then {{(0,(!w.dir 43).toNat)}} else branches (44-s) 0 0

theorem complete_cover {q : ℕ} {p : Tapes (Fin q)} {w : Path} {j s : ℕ}
    (hit : charge p w j s) (noD : ¬ occupied p s (siteD w s))
    (noO : ¬ occupied p (s+1) (siteO w s)) :
    j < s ∧ ∃ A ∈ complete w s, ∀ u ∈ A, found p w s u := by
  obtain ⟨lt,v⟩ := (hit.resolve_left noD).resolve_left noO
  refine ⟨lt,?_⟩
  unfold complete
  split
  · next e =>
      subst s
      rw [if_pos rfl] at v
      obtain ⟨x,hx,h⟩ := v
      rw [hx.2 rfl] at h
      refine ⟨_,mem_singleton_self _,fun u hu => ?_⟩
      rw [mem_singleton.mp hu]
      exact h
  · next e =>
      rw [if_neg e] at v
      apply tree_cover p w s (44-s) 0 0 (outer w s) _ v.1 v.2
      rw [outer_val,pow_zero,mul_one,add_zero,outerChild,Nat.mod_mod]

theorem complete_inside {w : Path} {s : ℕ} {A : Tips} (ha : A ∈ complete w s)
    {u : ℕ × ℕ} (hu : u ∈ A) :
    s+2+u.1 ≤ 45 ∧ u.2 ≤ 2^u.1 ∧
      (s+2+u.1 = 45 → retainedTip (w.dir s) u.1 u.2) := by
  unfold complete at ha
  split at ha
  · next e =>
      subst s
      rw [mem_singleton] at ha
      subst A
      rw [mem_singleton] at hu
      subst u
      cases w.dir 43 <;> simp [retainedTip]
  · next e =>
      have h := branches_inside ha hu
      simp only [inside,Nat.sub_zero,zero_add,one_mul] at h
      exact ⟨by omega,h.2.2.2,fun date => ⟨h.2.2.2,fun z => by omega⟩⟩

end Refresh

#print axioms Refresh.tree_cover
#print axioms Refresh.complete_cover
#print axioms Refresh.complete_inside
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
