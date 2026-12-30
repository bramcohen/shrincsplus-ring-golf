import HeavyInventory2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Reentry.Uniform2754.HighSource
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

variable {I : Type} (U : I → Lane) (f : ℕ → ℕ → ℚ)

theorem lanes_perm {xs ys : List I} (h : xs.Perm ys) :
    applyLanes U f xs = applyLanes U f ys := by
  induction h with
  | nil => rfl
  | cons i _ ih => simp only [applyLanes,ih]
  | swap i j xs =>
    funext a b
    simp only [applyLanes]
    ring
  | trans _ _ h g => exact h.trans g

theorem lanes_map (xs : List I) :
    applyLanes U f xs = applyLanes id f (xs.map U) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,applyLanes,id_eq,ih]

theorem lanes_constant (s : Finset I) (A : Lane) (h : ∀ i ∈ s, U i = A) :
    s.toList.map U = List.replicate s.card A := by
  have aux (xs : List I) (all : ∀ i ∈ xs, U i = A) :
      xs.map U = List.replicate xs.length A := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.map_cons,all i (by simp),ih (fun j hj => all j (by simp [hj])),
        List.length_cons,List.replicate_succ]
  simpa using aux s.toList (fun i hi => h i (mem_toList.mp hi))

variable [DecidableEq I]

theorem split_list (s t : Finset I) (h : t ⊆ s) :
    s.toList.Perm (t.toList ++ (s \ t).toList) := by
  refine (List.perm_ext_iff_of_nodup s.nodup_toList
    (List.nodup_append'.mpr ⟨t.nodup_toList, nodup_toList _,?_⟩)).mpr ?_
  · intro i hi hi'
    exact (mem_sdiff.mp (mem_toList.mp hi')).2 (mem_toList.mp hi)
  · intro i
    simp only [mem_toList,List.mem_append,mem_sdiff]
    by_cases e : i ∈ t
    · exact iff_of_true (h e) (.inl e)
    simp [e]

def grouped (C R O : Lane) (n a c : ℕ) :=
  List.replicate c C ++ List.replicate (a-c) R ++ List.replicate (n-a) O

theorem lanes_group [Fintype I] (C R O : Lane) (s t : Finset I) (h : t ⊆ s)
    (hc : ∀ i ∈ t, U i = C) (hr : ∀ i ∈ s \ t, U i = R) (ho : ∀ i ∈ univ \ s, U i = O) :
    applyLanes U f univ.toList =
      applyLanes id f (grouped C R O (Fintype.card I) s.card t.card) := by
  have e := (split_list univ s (subset_univ _)).trans
    ((split_list s t h).append_right (univ \ s).toList)
  rw [lanes_perm U f e,lanes_map U f,List.map_append,List.map_append,
    lanes_constant U t C hc,lanes_constant U _ R hr,lanes_constant U _ O ho,
    card_sdiff_of_subset h,card_sdiff_of_subset (subset_univ s),card_univ,grouped]

#print axioms lanes_perm
#print axioms lanes_map
#print axioms lanes_constant
#print axioms split_list
#print axioms lanes_group
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
