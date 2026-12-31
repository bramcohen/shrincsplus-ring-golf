import Uniform2752InteriorJointDesc
import Uniform2752InteriorBandGridCover
import Uniform2752InteriorBandOccupied
import Uniform2752InteriorBandLatePhysical

/-! One ordinary slot of the interior joint closure (InteriorJointClosure2752
section 2.3, cases 4a-4d). For fixed tapes, target path and digits, the
masses of the slot's choices `OrdTerm` sum to at least one. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint
open Finset Contacts Contacts.Cover Uniform2752InteriorBandTariff
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- The coefficient of an early ordinary term: the polynomial entries
it represents, when it is a small antichain. -/
def earlyCoeff (K : Consts) (q left : ℕ) (m : Finset GridKey) : ℚ :=
  if Sieve.Later.antichain id m ∧ m.card ≤ 4 then
    (((polynomial K q left).filter fun e =>
      decide (Sieve.Later.Words.represents (Sieve.Later.weight id) m e.1)).map
        fun e => (e.2 : ℚ) / K.weight).sum
  else 0

theorem earlyCoeff_nonneg (K : Consts) (q left : ℕ) (m : Finset GridKey) :
    0 ≤ earlyCoeff K q left m := by
  unfold earlyCoeff
  split
  · refine List.sum_nonneg fun x hx => ?_
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

theorem earlyCoeff_ge (K : Consts) (q left : ℕ) {m : Finset GridKey}
    (am : Sieve.Later.antichain id m) (sz : m.card ≤ 4) {J : List ℕ} {v : ℕ}
    (rep : Sieve.Later.Words.represents (Sieve.Later.weight id) m J)
    (mem : (J,v) ∈ polynomial K q left) :
    (v : ℚ) / K.weight ≤ earlyCoeff K q left m := by
  unfold earlyCoeff
  rw [if_pos ⟨am,sz⟩]
  refine List.single_le_sum (fun x hx => ?_) _ ?_
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact List.mem_map.mpr ⟨(J,v), List.mem_filter.mpr ⟨mem, decide_eq_true rep⟩, rfl⟩

variable {q : ℕ} (p : Tapes (Fin q)) (w : Path) (u : Fin q → ℕ → ℕ) (v : ℕ → ℕ)

/-- The data fixing the slot masses: the first failure `j`, whether the slot
is freed, the outer frame, the side of the late forest and the load's tariff. -/
structure SlotData where
  j : ℕ
  free : Prop
  frame : FrameOf
  side : ℕ
  K : Consts
  left : ℕ

/-- The mass of a choice at slot `t`. -/
def slotMass (S : SlotData) (t : ℕ) : OrdTerm → ℚ
  | .unit => if t = S.j ∨ S.free ∨ ¬ Unres p w u v t then 1 else 0
  | .direct => if ¬ (t = S.j ∨ S.free ∨ ¬ Unres p w u v t) ∧ Visited p t (siteD w t)
      then 1 else 0
  | .outer => if ¬ (t = S.j ∨ S.free ∨ ¬ Unres p w u v t) ∧ Visited p (t+1) (siteO w t)
      then 1 else 0
  | .earlyPoly m => if ¬ (t = S.j ∨ S.free ∨ ¬ Unres p w u v t) ∧ S.j < t ∧ t < 36 ∧
      ¬ Visited p t (siteD w t) ∧ ¬ Visited p (t+1) (siteO w t) ∧
      m.1 ⊆ Sieve.Later.Grid.occupied S.frame p t
      then earlyCoeff S.K q S.left m.1 else 0
  | .lateTree m => if ¬ (t = S.j ∨ S.free ∨ ¬ Unres p w u v t) ∧ S.j < t ∧ 36 ≤ t ∧
      ¬ Visited p t (siteD w t) ∧ ¬ Visited p (t+1) (siteO w t) ∧
      m.1 ∈ EndTree.forest (44-t) S.side ∧ ∀ a ∈ m.1, ∃ l, S.frame.marker p (t+2) a.1 a.2 l
      then 1 else 0

theorem slotMass_nonneg (S : SlotData) (t : ℕ) (τ : OrdTerm) : 0 ≤ slotMass p w u v S t τ := by
  cases τ <;> simp only [slotMass] <;> split_ifs <;> first
    | exact le_rfl | exact zero_le_one | exact earlyCoeff_nonneg _ _ _ _

theorem single_le {S : SlotData} {t : ℕ} (τ : OrdTerm) :
    slotMass p w u v S t τ ≤ ∑ σ, slotMass p w u v S t σ :=
  single_le_sum (fun σ _ => slotMass_nonneg p w u v S t σ) (mem_univ τ)

/-- The early terms of a slot pay at least one by the grid cover. -/
theorem early_sum (S : SlotData) (t : ℕ) (hu : 0 < S.K.weight)
    (check : Sieve.Later.Words.complete S.K q S.left = true)
    (enough : S.left ≤
      ((Sieve.Later.Grid.occupied S.frame p t).biUnion Sieve.Later.Grid.segment).card)
    (on : ∀ m : { s : Finset GridKey // s.card ≤ 4 },
      m.1 ⊆ Sieve.Later.Grid.occupied S.frame p t →
        slotMass p w u v S t (.earlyPoly m) = earlyCoeff S.K q S.left m.1) :
    1 ≤ ∑ σ, slotMass p w u v S t σ := by
  let occ := Sieve.Later.Grid.occupied S.frame p t
  let Fm : Finset (Finset GridKey) := univ.filter fun s => s.card ≤ 4
  have g0 := Sieve.Later.grid_cover (k := id) (S := univ.filter Sieve.Later.Grid.valid)
    (fun x hx => (mem_filter.mp hx).2) (Set.injOn_id _) S.K q S.left hu check Fm
    (earlyCoeff S.K q S.left) (fun m _ => earlyCoeff_nonneg _ _ _ _)
    (fun m _ am sz J v rep emit =>
      ⟨mem_filter.mpr ⟨mem_univ _, sz⟩, earlyCoeff_ge S.K q S.left am sz rep emit⟩)
    occ (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1.1⟩)
    (by simpa only [Function.comp_id] using enough)
  let T := Fm.filter fun m => m ⊆ occ
  let toTerm : Finset GridKey → OrdTerm := fun m =>
    if h : m.card ≤ 4 then .earlyPoly ⟨m,h⟩ else .unit
  have card (m) (hm : m ∈ T) : m.card ≤ 4 := (mem_filter.mp (mem_filter.mp hm).1).2
  have inj : Set.InjOn toTerm T := by
    intro x hx y hy e
    simp only [toTerm, dif_pos (card x hx), dif_pos (card y hy), OrdTerm.earlyPoly.injEq,
      Subtype.mk.injEq] at e
    exact e
  have eq : ∑ m ∈ T, earlyCoeff S.K q S.left m = ∑ σ ∈ T.image toTerm, slotMass p w u v S t σ := by
    rw [sum_image inj]
    refine sum_congr rfl fun m hm => ?_
    simp only [toTerm, dif_pos (card m hm)]
    exact (on ⟨m, card m hm⟩ (mem_filter.mp hm).2).symm
  have g : 1 ≤ ∑ m ∈ T, earlyCoeff S.K q S.left m := by convert g0
  calc (1 : ℚ) ≤ ∑ m ∈ T, earlyCoeff S.K q S.left m := g
    _ = _ := eq
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun σ _ _ => slotMass_nonneg p w u v S t σ)

theorem late_mem {t b : ℕ} (h1 : 36 ≤ t) (h2 : t < 44) (bit : b ≤ 1) {A : EndTree.Term}
    (hA : A ∈ EndTree.forest (44-t) b) : A ∈ lateTerms := by
  unfold lateTerms
  rw [mem_biUnion]
  refine ⟨44-t, ?_, ?_⟩
  · rw [mem_Icc]; omega
  · rw [mem_biUnion]; exact ⟨b, mem_range.mpr (by omega), hA⟩

attribute [local irreducible] lateTerms EndTree.forest EndTree.tree in
/-- Cases 4a-4d: at every slot the choices pay at least one. The early
book enters as the coverage bound `enough`, the late side as `bit`. -/
theorem slot_cover (S : SlotData) (t : ℕ) (ht : t < 44)
    (first : First p w u v S.j)
    (ok : S.j < t → Valid p w u v t)
    (hf : S.frame.site = Cover.outer w t) (bit : S.side ≤ 1)
    (early : S.j < t → t < 36 → Unres p w u v t → ¬ Visited p t (siteD w t) →
      ¬ Visited p (t+1) (siteO w t) →
      0 < S.K.weight ∧ Sieve.Later.Words.complete S.K q S.left = true ∧
        S.left ≤ ((Sieve.Later.Grid.occupied S.frame p t).biUnion
          Sieve.Later.Grid.segment).card) :
    1 ≤ ∑ σ, slotMass p w u v S t σ := by
  by_cases skip : t = S.j ∨ S.free ∨ ¬ Unres p w u v t
  · have e : slotMass p w u v S t .unit = 1 := by simp only [slotMass, if_pos skip]
    exact e ▸ single_le p w u v .unit
  have un : Unres p w u v t := by tauto
  by_cases vD : Visited p t (siteD w t)
  · have e : slotMass p w u v S t .direct = 1 := by simp only [slotMass, if_pos (And.intro skip vD)]
    exact e ▸ single_le p w u v .direct
  by_cases vO : Visited p (t+1) (siteO w t)
  · have e : slotMass p w u v S t .outer = 1 := by simp only [slotMass, if_pos (And.intro skip vO)]
    exact e ▸ single_le p w u v .outer
  rcases lt_trichotomy t S.j with lt | eq | gt
  · rcases pre_slots p w u v S.j first t lt with h | h | h
    · exact absurd h (by tauto)
    · exact absurd h vD
    · exact absurd h vO
  · exact absurd (Or.inl eq) skip
  by_cases e36 : t < 36
  · obtain ⟨hu,check,enough⟩ := early gt e36 un vD vO
    refine early_sum p w u v S t hu check enough fun m hm => ?_
    simp only [slotMass, if_pos (And.intro skip (And.intro gt (And.intro e36 (And.intro vD (And.intro vO hm)))))]
  obtain ⟨A,hA,occ⟩ := late_term p w u v t ht (ok gt) un vD vO S.frame hf S.side bit
  have h36 : 36 ≤ t := by omega
  have hA' : A ∈ EndTree.forest (44-t) S.side := hA
  have bt : S.side ≤ 1 := bit
  have mem : A ∈ lateTerms := by
    have := @late_mem t S.side h36 ht bt A hA'
    exact this
  let m : LateTerm := Subtype.mk A mem
  have e : slotMass p w u v S t (.lateTree m) = 1 := by
    show (if _ then (1 : ℚ) else 0) = 1
    exact if_pos (And.intro skip (And.intro gt (And.intro h36 (And.intro vD (And.intro vO
      (And.intro hA occ))))))
  exact e ▸ single_le p w u v (.lateTree m)

#print axioms early_sum
#print axioms slot_cover

end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint
