import Uniform2752LargeFirstLaw
import Uniform2752LargeSweepBalance
import Mathlib.Data.Fintype.Perm

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Ordering

theorem cancel {X : Type} [Fintype X] [DecidableEq X] (S : Finset X) (m : ℕ) (h : S.card = m)
    (price : (Fin m → X) → ℚ) (pos : ∀ f, 0 ≤ price f) (a : ℚ)
    (cover : ∀ f : Fin m → X, Function.Injective f → (univ.image f) = S → a ≤ price f) :
    a ≤ (∑ f, price f) / (m.factorial : ℚ) := by
  let e : Fin m ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S |>.trans h)).symm
  let perm (p : Equiv.Perm (Fin m)) (i : Fin m) : X := (e (p i)).val
  have ip : Function.Injective perm := by
    intro p q he
    exact Equiv.ext (fun i => e.injective (Subtype.ext (congrFun he i)))
  have enum (p : Equiv.Perm (Fin m)) : univ.image (perm p) = S := by
    ext x
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      exact (e (p i)).property
    · intro hx
      obtain ⟨i,hi⟩ := (p.trans e).surjective ⟨x,hx⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  have hm : (0 : ℚ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [le_div_iff₀ hm]
  calc
    _ = ∑ _p : Equiv.Perm (Fin m), a := by
      rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ p, price (perm p) := sum_le_sum fun p _ =>
      cover _ (fun _ _ he => p.injective (e.injective (Subtype.ext he))) (enum p)
    _ = ∑ f ∈ univ.image perm, price f := (sum_image ip.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun f _ _ => pos f

variable {L : Type} [DecidableEq L]

def additional (S : Finset L) : Option L → Finset L
  | none => S
  | some x => S.erase x

theorem extra_count (S : Finset L) (f : Option L) (hf : ∀ l, f = some l → l ∈ S)
    (t : L → Fin 4) :
    (additional S f).card = S.card - must (f.map t) := by
  cases f with
  | none => simp [additional,must]
  | some x => simp [additional,must,card_erase_of_mem (hf x rfl)]

theorem arrivals [Fintype L] (S : Finset L) (f : Option L) (hf : ∀ l, f = some l → l ∈ S)
    (t : L → Fin 4) (m : ℕ) (hm : S.card - must (f.map t) = m)
    (price : (Fin m → Fin 4) → (Fin m → L) → ℚ)
    (pos : ∀ a g, 0 ≤ price a g) (x : ℚ)
    (cover : ∀ g : Fin m → L, Function.Injective g → univ.image g = additional S f →
      x ≤ price (t ∘ g) g) :
    x ≤ (∑ a, ∑ g, price a g) / (m.factorial : ℚ) := by
  rw [sum_comm]
  refine cancel (additional S f) m ((extra_count S f hf t).trans hm)
    (fun g => ∑ a, price a g) (fun g => sum_nonneg fun a _ => pos a g) x ?_
  intro g inj im
  exact (cover g inj im).trans
    (single_le_sum (f := fun a => price a g) (fun a _ => pos a g) (mem_univ _))

def freshSet (C : ℕ → Finset L) :=
  (range 4).biUnion fun i => C (i+1) \ C i

theorem hasTurn {C : ℕ → Finset L} {x : L} (h : x ∈ freshSet C) :
    ∃ i : Fin 4, x ∈ C (i.val+1) ∧ x ∉ C i.val := by
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp h
  exact ⟨⟨j,mem_range.mp hj⟩,mem_sdiff.mp hx⟩

def turn (C : ℕ → Finset L) (x : L) :=
  if hx : x ∈ freshSet C then (hasTurn hx).choose else 0

theorem at_turn {C : ℕ → Finset L} {x : L} (h : x ∈ freshSet C) :
    x ∈ C ((turn C x).val+1) ∧ x ∉ C (turn C x).val := by
  rw [turn,dif_pos h]
  exact (hasTurn h).choose_spec

theorem unique_turn (C : ℕ → Finset L)
    (run : ∀ i j, i ≤ j → j < 4 → ∀ x ∈ C i, x ∈ C (j+1) → x ∈ C j)
    {x : L} (i : Fin 4) (h : x ∈ C (i.val+1)) (hn : x ∉ C i.val) :
    turn C x = i ∧ x ∉ C 0 := by
  have mem : x ∈ freshSet C :=
    mem_biUnion.mpr ⟨i.val,mem_range.mpr i.isLt,mem_sdiff.mpr ⟨h,hn⟩⟩
  obtain ⟨e,n⟩ := at_turn mem
  refine ⟨?_,fun x0 => hn (run 0 i.val (Nat.zero_le _) i.isLt x x0 h)⟩
  rcases lt_trichotomy (turn C x).val i.val with l|l|l
  · exact (hn (run _ _ l i.isLt x e h)).elim
  · exact Fin.ext l
  · exact (n (run _ _ l (turn C x).isLt x h e)).elim


theorem schedule {q : ℕ} (C : ℕ → Finset (Fin q))
    (run : ∀ i j, i ≤ j → j < 4 → ∀ x ∈ C i, x ∈ C (j+1) → x ∈ C j)
    (f : Option (Fin q)) (hf : ∀ l, f = some l → l ∈ freshSet C)
    (m : ℕ) (hm : (freshSet C).card -
      must (f.map (turn C)) = m)
    (price : (Fin m → Fin 4) → (Fin m → Fin q) → ℚ)
    (pos : ∀ t g, 0 ≤ price t g) (x : ℚ)
    (cover : ∀ (t : Fin m → Fin 4) (g : Fin m → Fin q), Function.Injective g →
      univ.image g = additional (freshSet C) f →
      (∀ i, g i ∉ C 0 ∧ g i ∈ C ((t i).val+1) ∧
        g i ∉ C (t i).val) → x ≤ price t g) :
    x ≤ (∑ t, ∑ g, price t g) / (m.factorial : ℚ) := by
  refine arrivals _ f hf (turn C) m hm price pos x ?_
  intro g inj im
  apply cover _ g inj im
  intro i
  have ha : g i ∈ additional (freshSet C) f :=
    by rw [← im]; exact mem_image_of_mem g (mem_univ i)
  have hs : g i ∈ freshSet C := by
    cases f with
    | none => exact ha
    | some l => exact mem_of_mem_erase ha
  obtain ⟨entry,prior⟩ := at_turn hs
  exact ⟨(unique_turn _ run (turn C (g i)) entry prior).2,entry,prior⟩


open Contacts Paths Batch MiddleBand SweepMatrix
open _root_.Alias29.Digest (Ticket)

theorem actual_arrivals {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket) (z : Fin 11)
    (f : Option (Fin q)) (hf : ∀ l, f = some l → l ∈ freshSet (SweepMatrix.active k a r z))
    (m : ℕ) (hm : arrivals11 (MiddleBand.physical k q) a r z -
      must (f.map (turn (SweepMatrix.active k a r z))) = m)
    (price : (Fin m → Fin 4) → (Fin m → Fin q) → ℚ)
    (pos : ∀ t g, 0 ≤ price t g) (x : ℚ)
    (cover : ∀ (t : Fin m → Fin 4) (g : Fin m → Fin q), Function.Injective g →
      univ.image g = additional (freshSet (SweepMatrix.active k a r z)) f →
      (∀ i, g i ∉ SweepMatrix.active k a r z 0 ∧ g i ∈ SweepMatrix.active k a r z ((t i).val+1) ∧
        g i ∉ SweepMatrix.active k a r z (t i).val) → x ≤ price t g) :
    x ≤ (∑ t, ∑ g, price t g) / (m.factorial : ℚ) := by
  rw [arrivals11_eq] at hm
  exact schedule (SweepMatrix.active k a r z)
    (central_run (fun l => Event.path k (a l)) (Event.path k r) (4*z.val))
    f hf m hm price pos x cover

end Ordering

#print axioms Ordering.cancel
#print axioms Ordering.schedule
#print axioms Ordering.actual_arrivals
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
