import Uniform2754ChainRimScalar
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Assignment Pool Pool.BidRow Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {J : Type} [Fintype J] [DecidableEq J] {q d e r : ℕ}

variable {D G : Type} [Fintype D] [DecidableEq D] [Fintype G] [DecidableEq G]
def rest (s : D ↪ J) (t : G ↪ J) := (univ.image s ∪ univ.image t)ᶜ

omit [Fintype D] [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] in
theorem bookPrice (s : D ↪ J) (t : G ↪ J) (L : List D) (M : List G)
    (V : Finset D) (K : J → ℚ × Cost) (g : D → Cost) (y : G → Cost)
    (v : List J) (X : Vectors) (idle : ((v.map K).map Prod.snd).Perm X)
    (init : ∀ d ∉ V,(K (s d)).2 = g d)
    (late : ∀ i,(K (t i)).2 = y i) :
    (((((v ++ ((L.filter (· ∉ V)).map s)) ++ M.map t).map K).map Prod.snd)).Perm
      (Assignment.keep g V L ++ (M.map y ++ X)) := by
  have a : ((((L.filter (· ∉ V)).map s).map K).map Prod.snd) = Assignment.keep g V L := by
    rw [keepFilter,List.map_map,List.map_map]
    exact List.map_congr_left fun d hd => init d (of_decide_eq_true (List.mem_filter.mp hd).2)
  have z : ((M.map t).map K).map Prod.snd = M.map y := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun i _ => late i
  simp only [List.map_append,a,z,List.append_assoc]
  exact (idle.append_right _).trans (by simpa using
    (List.perm_append_comm (l₁:=X) (l₂:=Assignment.keep g V L ++ M.map y)))

theorem layout (s : D ↪ J) (t : G ↪ J) (L : List D) (M : List G)
    (nd : L.Nodup) (full : L.toFinset = univ)
    (nd' : M.Nodup) (full' : M.toFinset = univ)
    (V : Finset D) (shared : ∀ d,s d ∈ univ.image t ↔ d ∈ V) :
    let v := (rest s t).toList
    let a := (L.filter (· ∉ V)).map s
    let z := M.map t
    ((v++a)++z).Nodup ∧ (∀ j,j ∈ (v++a)++z) ∧
    a.length = Fintype.card D - V.card ∧ z.length = Fintype.card G := by
  intro v a z
  have has (d : D) : d ∈ L := List.mem_toFinset.mp (by rw [full];exact mem_univ _)
  have has' (i : G) : i ∈ M := List.mem_toFinset.mp (by rw [full'];exact mem_univ _)
  have idle (j : J) : j ∈ v ↔ j ∉ univ.image s ∧ j ∉ univ.image t := by
    simp [v,rest,not_or]
  have first (j : J) : j ∈ a ↔ ∃ d,d ∉ V ∧ s d = j := by simp [a,has]
  have last (j : J) : j ∈ z ↔ j ∈ univ.image t := by simp [z,has']
  refine ⟨?_,?_,?_,?_⟩
  · refine List.nodup_append'.mpr ⟨List.nodup_append'.mpr ⟨Finset.nodup_toList _,
      (nd.filter _).map s.injective,?_⟩,nd'.map t.injective,?_⟩
    · intro j hj h
      obtain ⟨d,_,rfl⟩ := (first j).mp h
      exact ((idle _).mp hj).1 (mem_image_of_mem _ (mem_univ _))
    intro j hj h
    rcases List.mem_append.mp hj with hv|ha
    · exact ((idle _).mp hv).2 ((last _).mp h)
    obtain ⟨d,hd,rfl⟩ := (first j).mp ha
    exact hd ((shared d).mp ((last _).mp h))
  · intro j
    rw [List.mem_append,List.mem_append,idle,first,last]
    by_cases h : j ∈ univ.image t
    · exact .inr h
    by_cases e : j ∈ univ.image s
    · obtain ⟨d,_,rfl⟩ := mem_image.mp e
      exact .inl (.inr ⟨d,mt (shared d).mpr h,rfl⟩)
    exact .inl (.inl ⟨e,h⟩)
  · have eq : (L.filter (· ∉ V)).toFinset = Vᶜ := by ext; simp [has]
    unfold a
    rw [List.length_map,←List.toFinset_card_of_nodup (nd.filter _),eq,card_compl]
  · unfold z
    rw [List.length_map,←List.toFinset_card_of_nodup nd',full',card_univ]

#print axioms layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
