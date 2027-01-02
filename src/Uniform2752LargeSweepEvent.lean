import Uniform2752LargeSweepFlat
import Uniform2752LargeSweepJoined
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
noncomputable section
set_option autoImplicit false
open Finset
variable {X : Type} [Fintype X] [DecidableEq X]
open scoped Classical

/-- Possible unions of monomials supported on T. -/
def realizable (T : Finset X) : List (Root X) → Finset X → Prop
  | [], A => A = ∅
  | v :: vs, A => ∃ U B, U ⊆ T ∧ v.coeff U ≠ 0 ∧ realizable T vs B ∧ A = B ∪ U

/-- Each slot covers the realized event. Two supported terms from
different slots are disjoint and every permitted edge points forward. -/
def covered (E : X → X → Prop) (T : Finset X) : List (Root X) → Prop
  | [] => True
  | v :: vs =>
    1 ≤ ∑ U ∈ T.powerset, v.coeff U ∧ covered E T vs ∧
    ∀ U, U ⊆ T → v.coeff U ≠ 0 → ∀ B, realizable T vs B →
      Disjoint B U ∧ outward E U (B ∪ U)

theorem integrate_nonneg (E : X → X → Prop) (vs : List (Root X))
    (F : Finset X → ℚ) (h : ∀ A, 0 ≤ F A) : 0 ≤ integrate E vs F := by
  induction vs generalizing F with
  | nil => exact h ∅
  | cons v vs ih =>
    rw [integrate]
    refine sum_nonneg fun U _ => mul_nonneg (v.hc U) (ih _ fun A => ?_)
    split
    · exact h _
    · exact le_rfl

theorem integrate_cover (E : X → X → Prop) (T : Finset X) (vs : List (Root X))
    (ok : covered E T vs) (F : Finset X → ℚ) (h : ∀ A, 0 ≤ F A)
    (hit : ∀ A, realizable T vs A → 1 ≤ F A) :
    1 ≤ integrate E vs F := by
  induction vs generalizing F with
  | nil => exact hit ∅ rfl
  | cons v vs ih =>
    rw [covered] at ok
    rw [integrate]
    apply ok.1.trans
    apply le_trans (b := ∑ U ∈ T.powerset, v.coeff U * integrate E vs (fun A =>
      if Disjoint A U ∧ outward E U (A ∪ U) then F (A ∪ U) else 0))
    · refine sum_le_sum fun U hu => ?_
      by_cases hz : v.coeff U = 0
      · simp [hz]
      have sub := mem_powerset.mp hu
      refine le_mul_of_one_le_right (v.hc U) (ih ok.2.1 _ ?_ ?_)
      · intro A
        split
        · exact h _
        · exact le_rfl
      · intro A ha
        rw [if_pos (ok.2.2 U sub hz A ha)]
        exact hit _ ⟨U,A,sub,hz,ha,rfl⟩
    · refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun U _ _ =>
        mul_nonneg (v.hc U) (integrate_nonneg _ _ _ fun A => ?_)
      split
      · exact h _
      · exact le_rfl

theorem realizable_subset (T : Finset X) (vs : List (Root X)) (A : Finset X)
    (h : realizable T vs A) : A ⊆ T := by
  induction vs generalizing A with
  | nil =>
    rw [realizable] at h
    exact h ▸ empty_subset _
  | cons v vs ih =>
    rw [realizable] at h
    obtain ⟨U,B,hu,_,hb,rfl⟩ := h
    exact union_subset (ih B hb) hu
variable {X Y : Type} [Fintype X] [DecidableEq X]
open scoped Classical

theorem integrate_linear (E : X → X → Prop) (vs : List (Root X))
    (I : Finset Y) (w : Y → ℚ) (G : Y → Finset X → ℚ) :
    integrate E vs (fun A => ∑ y ∈ I, G y A * w y) =
      ∑ y ∈ I, integrate E vs (G y) * w y := by
  induction vs generalizing G with
  | nil => rfl
  | cons v vs ih =>
    simp only [integrate,sum_mul]
    rw [sum_comm (s := I)]
    refine sum_congr rfl fun U _ => ?_
    simp only [mul_assoc,← mul_sum]
    apply congrArg (fun x => v.coeff U * x)
    rw [← ih (fun y A => if Disjoint A U ∧ outward E U (A ∪ U) then G y (A ∪ U) else 0)]
    apply congrArg (integrate E vs)
    funext A
    by_cases p : Disjoint A U ∧ outward E U (A ∪ U)
    · simp only [if_pos p]
    · simp [p]

def contactMass (vs : List (Root X)) (I : Finset Y) (w : Y → ℚ) (T : Y → Finset X)
    (R A : Finset X) : ℚ :=
  ∑ y ∈ I, (if Disjoint A R ∧ realizable (T y) vs A ∧ A ∪ R ⊆ T y then (1 : ℚ) else 0) * w y

theorem mass_cover (E : X → X → Prop) (vs : List (Root X))
    (I : Finset Y) (w : Y → ℚ) (T : Y → Finset X) (R : Finset X)
    (hw : ∀ y ∈ I, 0 ≤ w y) (ok : ∀ y ∈ I, covered E (T y) vs)
    (terminal : ∀ y ∈ I, R ⊆ T y)
    (outside : ∀ y ∈ I, ∀ A, realizable (T y) vs A → Disjoint A R) :
    ∑ y ∈ I, w y ≤ integrate E vs (contactMass vs I w T R) := by
  unfold contactMass
  rw [integrate_linear E vs I w (fun y A =>
    if Disjoint A R ∧ realizable (T y) vs A ∧ A ∪ R ⊆ T y then (1 : ℚ) else 0)]
  refine sum_le_sum fun y hy => le_mul_of_one_le_left (hw y hy)
    (integrate_cover E (T y) vs (ok y hy) _ ?_ ?_)
  · intro A
    split
    · exact zero_le_one
    · exact le_rfl
  · intro A ha
    have sub : A ⊆ T y := realizable_subset (T y) vs A ha
    rw [if_pos ⟨outside y hy A ha,ha,union_subset sub (terminal y hy)⟩]
variable {X : Type} [Fintype X] [DecidableEq X]

def owns (v : Root X) (x : X) := ∃ U, v.coeff U ≠ 0 ∧ x ∈ U

theorem realized_owner (T : Finset X) (vs : List (Root X)) (A : Finset X)
    (h : realizable T vs A) (x : X) (hx : x ∈ A) : ∃ v ∈ vs, owns v x := by
  induction vs generalizing A with
  | nil =>
    rw [realizable] at h
    simp [h] at hx
  | cons v vs ih =>
    rw [realizable] at h
    obtain ⟨U,B,_,hu,hb,rfl⟩ := h
    rcases mem_union.mp hx with left | right
    · obtain ⟨w,hw,hy⟩ := ih B hb left
      exact ⟨w,List.mem_cons_of_mem _ hw,hy⟩
    · exact ⟨v,by simp,U,hu,right⟩

theorem covered_of_order (E : X → X → Prop) (T : Finset X) (vs : List (Root X))
    (slot : X → ℕ) (idx : Root X → ℕ)
    (order : vs.Pairwise (fun v w => idx w < idx v))
    (owner : ∀ v ∈ vs, ∀ x, owns v x → slot x = idx v)
    (direction : ∀ x y, E x y → slot x < slot y)
    (hit : ∀ v ∈ vs, 1 ≤ ∑ U ∈ T.powerset, v.coeff U) :
    covered E T vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨past,sorted⟩ := List.pairwise_cons.mp order
    have older (w) (hw : w ∈ vs) := owner w (List.mem_cons_of_mem _ hw)
    rw [covered]
    refine ⟨hit v (by simp),ih sorted older (fun w hw => hit w (List.mem_cons_of_mem _ hw)),?_⟩
    intro U _ hu B hb
    have latest (x) (hx : x ∈ U) := owner v (by simp) x ⟨U,hu,hx⟩
    have early (x) (hx : x ∈ B) : slot x < idx v := by
      obtain ⟨w,hw,own⟩ := realized_owner T vs B hb x hx
      rw [older w hw x own]
      exact past w hw
    constructor
    · exact disjoint_left.mpr fun x hx hy => (early x hx).ne (latest x hy)
    · intro x hx y hy e
      have after := direction x y e
      rw [latest x hx] at after
      rcases mem_union.mp hy with left | right
      · exact (early y left).not_ge after.le
      · exact after.ne (latest y right).symm
end
noncomputable section
set_option autoImplicit false
open Finset
variable {X Y S L : Type} [Fintype X] [DecidableEq X] [Fintype L]
open scoped Classical

/-- Every realized term needs just one record estimate for its fixed
contacts, even when several terms yield the same site set. -/
theorem event_price (E : X → X → Prop) (all : List (Root X)) (b P : X → ℚ)
    (e : X → X → ℚ) (hb : ∀ x, 0 ≤ b x) (he : ∀ x y, 0 ≤ e x y)
    (price : ∀ y, b y + (all.map fun v => ∑ x, v.a x * v.edge x y).sum ≤ P y)
    (select : ∀ v ∈ all, ∀ J, acquire v.coeff P J ≤ v.H * ∏ x ∈ J, v.a x)
    {us : List (Root X)} (sub : us.Sublist all) (common : ∀ v ∈ us, v.edge = e)
    (I : Finset Y) (w : Y → ℚ) (T : Y → Finset X) (R : Finset X)
    (hw : ∀ y ∈ I, 0 ≤ w y) (ok : ∀ y ∈ I, covered E (T y) us.reverse)
    (terminal : ∀ y ∈ I, R ⊆ T y)
    (outside : ∀ y ∈ I, ∀ A, realizable (T y) us.reverse A → Disjoint A R)
    (estimate : ∀ A, Disjoint A R → (∃ y ∈ I, realizable (T y) us.reverse A) →
      ∃ q : RecordProcess S L X E b e R A,
        (∑ y ∈ I, if A ∪ R ⊆ T y then w y else 0) ≤ q.total) :
    ∑ y ∈ I, w y ≤ (us.map Root.H).prod * ∏ x ∈ R, P x := by
  apply (mass_cover E us.reverse I w T R hw ok terminal outside).trans
  refine records_price (S := S) (L := L) all P hb he price select sub common _ ?_ ?_
  · intro A hd
    simp [contactMass,hd]
  · intro A hd
    by_cases h : ∃ y ∈ I, realizable (T y) us.reverse A
    · obtain ⟨q,hq⟩ := estimate A hd h
      right
      refine ⟨q,le_trans ?_ hq⟩
      refine sum_le_sum fun y hy => ?_
      by_cases cond : A ∪ R ⊆ T y
      · by_cases possible : realizable (T y) us.reverse A <;>
          simp [cond,possible,hd,hw y hy]
      · simp [cond]
    · left
      have impossible : ∀ y ∈ I, ¬ realizable (T y) us.reverse A :=
        fun y hy hp => h ⟨y,hy,hp⟩
      exact le_of_eq (sum_eq_zero fun y hy => by simp [impossible y hy])
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
