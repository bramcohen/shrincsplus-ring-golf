import Uniform2754HighSourceOrderedEventOrdPinConfigurations
import Uniform2754HighSourceOrderedEventOrdForestPays
import Uniform2754HighSourceOrderedEventOrdForestCoord

/-! The first eleven sites along a path have binary indices before
wraparound. Every joint label comes from a different binary prefix. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
open Finset ForestMass ForestJoint
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

variable {path : ℕ → Site} {bits : ℕ → Bool}
  {P A : Finset Pin} {p : Pin} {E : Field} {b : ℕ → ℚ} {t n : ℕ} {x : Site}

def prefixVal (bits : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 => 2 * prefixVal bits t + (bits t).toNat

def InArc (start : Site) (bits : ℕ → Bool) (t : ℕ) (x : Site) : Prop :=
  ∃ i : ℕ, i < 2^t ∧ i ≠ prefixVal bits t ∧
    zc x = 2^t * zc start + (i : ZMod 2049)

variable {s : Site}
theorem InArc.down (h : InArc s bits t x) (d : Bool) :
    InArc s bits (t+1) (step x d) := by
  obtain ⟨i,hi,hne,hx⟩ := h
  refine ⟨2*i+d.toNat,?_,?_,?_⟩
  · rw [pow_succ]
    cases d <;> simp <;> omega
  · rw [prefixVal]
    cases d <;> cases bits t <;> simp <;> omega
  · rw [step_zc,hx,pow_succ]
    push_cast
    ring

theorem prefix_lt (bits : ℕ → Bool) (t : ℕ) : prefixVal bits t < 2^t := by
  induction t with
  | zero => simp [prefixVal]
  | succ t ih =>
    rw [prefixVal,pow_succ]
    cases bits t <;> simp <;> omega

variable (hp : ∀ t, path (t+1) = step (path t) (bits t))
local notation "R" => fullRoots path bits
local notation "Arc" => InArc (path 0) bits

include hp in
theorem path_index (t : ℕ) : zc (path t) = 2^t * zc (path 0) + (prefixVal bits t : ZMod 2049) := by
  induction t with
  | zero => simp [prefixVal]
  | succ t ih =>
    rw [hp,step_zc,ih,prefixVal,pow_succ]
    push_cast
    ring

include hp in
theorem root_arc (hx : x ∈ R t) : Arc t x := by
  cases t with
  | zero => simp [fullRoots] at hx
  | succ t =>
    simp only [fullRoots] at hx
    split at hx
    · rw [mem_singleton,Nat.add_sub_cancel] at hx
      subst x
      have h := prefix_lt bits t
      refine ⟨2*prefixVal bits t + (!bits t).toNat,?_,?_,?_⟩
      · rw [pow_succ]
        cases bits t <;> simp <;> omega
      · rw [prefixVal]
        cases bits t <;> simp
      · rw [rt,step_zc,path_index hp t,pow_succ]
        push_cast
        ring
    · contradiction

theorem no_pair_ten (h : InArc s bits 10 x) (k : InArc s bits 10 (sh x)) : False := by
  obtain ⟨i,hi,_,hx⟩ := h
  obtain ⟨j,hj,_,hy⟩ := k
  rw [sh_zc,hx,add_assoc] at hy
  have he : (↑(i+1024) : ZMod 2049) = ↑j := by
    push_cast
    exact add_left_cancel hy
  have hv := congrArg ZMod.val he
  rw [ZMod.val_natCast,ZMod.val_natCast] at hv
  norm_num at hi hj
  omega

include hp in
theorem not_path_eleven (h : Arc 11 (path 11)) : False := by
  obtain ⟨i,hi,hne,hx⟩ := h
  rw [path_index hp 11] at hx
  have hv := congrArg ZMod.val (add_left_cancel hx)
  rw [ZMod.val_natCast,ZMod.val_natCast] at hv
  have hk := prefix_lt bits 11
  norm_num at hi hk
  omega

theorem label_arc (hx : InArc s bits t x) (ha : p ∈ A)
    (h : label (fullRoots path bits) b P E n t x A ≠ 0) :
    InArc s bits p.1 p.2 := by
  induction n generalizing t x A with
  | zero => simp [label] at h
  | succ n ih =>
    by_cases he : p = (t,x)
    · rw [he]
      exact hx
    simp only [label] at h
    split at h
    · contradiction
    have hv := right_ne_zero_of_mul h
    unfold ForestJoint.cost at hv
    obtain ⟨g,hg,hv⟩ := exists_ne_zero_of_sum_ne_zero hv
    have hm := mem_erase.mpr ⟨he,ha⟩
    rw [← (mem_filter.mp hg).2.2.2] at hm
    obtain ⟨c,hc,hp⟩ := mem_biUnion.mp hm
    have hl : ForestJoint.leg (fullRoots path bits) P E (label (fullRoots path bits) b P E n)
        t x c (g c) ≠ 0 := fun h0 => hv (prod_eq_zero hc h0)
    rw [ForestJoint.leg,if_neg (nonempty_iff_ne_empty.mp ⟨p,hp⟩)] at hl
    split at hl
    · contradiction
    obtain ⟨y,hy,d,rfl⟩ := (mem_kids _ _).mp hc
    rw [mem_singleton] at hy
    subst y
    exact ih (hx.down d) hp (right_ne_zero_of_mul hl)

include hp in
theorem release_arc (ha : p ∈ A) (h : ForestJoint.release R P E (labels R b P E n) t A ≠ 0) :
    Arc p.1 p.2 := by
  unfold ForestJoint.release at h
  obtain ⟨g,hg,hv⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [← (mem_filter.mp hg).2.2.2] at ha
  obtain ⟨c,hc,hp'⟩ := mem_biUnion.mp ha
  obtain ⟨y,hy,d,rfl⟩ := (mem_kids _ _).mp hc
  have hl : ForestJoint.leg R P E (labels R b P E n) t y (step y d) (g (step y d)) ≠ 0 := by
    intro hz
    exact hv (prod_eq_zero hy
      (prod_eq_zero ((mem_kids _ _).mpr ⟨y,mem_singleton_self _,d,rfl⟩) hz))
  rw [ForestJoint.leg,if_neg (nonempty_iff_ne_empty.mp ⟨p,hp'⟩)] at hl
  split at hl
  · contradiction
  exact label_arc ((root_arc hp hy).down d) hp' (right_ne_zero_of_mul hl)

include hp in
theorem budget_arc {m : ℕ} (ha : p ∈ A)
    (h : ForestJoint.budget R P E (labels R b P E n) m t A ≠ 0) : Arc p.1 p.2 := by
  induction m generalizing t A with
  | zero => simp [ForestJoint.budget,nonempty_iff_ne_empty.mp (show A.Nonempty from ⟨p,ha⟩)] at h
  | succ m ih =>
    rw [ForestJoint.budget] at h
    obtain ⟨B,_,hv⟩ := exists_ne_zero_of_sum_ne_zero h
    by_cases hh : p ∈ B
    · exact release_arc hp hh (left_ne_zero_of_mul hv)
    exact ih (mem_sdiff.mpr ⟨ha,hh⟩) (right_ne_zero_of_mul hv)

include hp in
theorem early_support (h : ForestJoint.joint R b P E n ≠ 0) (hpairs : paired P) :
    (∀ x, (10,x) ∉ P) ∧ (11,path 11) ∉ P := by
  have ha : ∀ q ∈ P, Arc q.1 q.2 := fun _ hm => budget_arc hp hm h
  refine ⟨fun y hy => ?_,fun hm => not_path_eleven hp (ha _ hm)⟩
  rcases hpairs _ hy with hz|⟨z,hz,he⟩
  · exact no_pair_ten (ha _ hy) (ha _ hz)
  · change sh z = y at he
    subst y
    exact no_pair_ten (ha _ hz) (ha _ hy)

#print axioms early_support
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
