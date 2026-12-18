import Uniform2754HighSourceProducer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Cover Finset Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ} {xs : List (Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)} {t : ℕ}

def body (a : Tile) : Bool :=
  !decide (a.1 ≤ 9 ∧ (a.2 = 0 ∨ a.2 = size a.1))

def core (xs : List (Mark (Fin n))) := xs.filter (body ∘ forget)

theorem roleList (e : Complete f p t 11 xs) : (xs.map role).Nodup := by
  have inj := roleUnique (f:=f) (p:=p) (t:=t) xs.get
    (fun i => (Band.Trail.after _ e _ (List.get_mem xs i)).1)
    (Band.injectLeft e) (Band.inject e)
  rw [List.nodup_iff_injective_get]
  intro i j eq
  apply Fin.ext
  exact congrArg (fun q : Fin xs.length => q.val) (inj (a₁:=⟨i.val,by simpa using i.isLt⟩)
    (a₂:=⟨j.val,by simpa using j.isLt⟩) (by simpa using eq))

theorem keyList (e : Complete f p t 11 xs) : ((core xs).map Mark.key).Nodup := by
  have sub : (core xs).Sublist xs := List.filter_sublist
  have nod := (roleList e).sublist (sub.map role)
  have eq : (core xs).map role = ((core xs).map Mark.key).map (Sum.inl (β:=Bool)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a h
    have ok := (List.mem_filter.mp h).2
    simp [Function.comp,body,forget] at ok
    simp [role,Function.comp]
    split_ifs <;> simp_all
  rw [eq] at nod
  exact nod.of_map _

theorem lengthPartition {α : Type} (P : α → Bool) (l : List α) :
    (l.filter P).length + (l.filter (fun x => !(P x))).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : P a <;> simp [h] <;> omega

theorem keepLength (e : Complete f p t 11 xs) : xs.length - 2 ≤ (core xs).length := by
  let P := body ∘ (forget (H:=Fin n))
  let removed := xs.filter (fun x => !(P x))
  have sub : removed.Sublist xs := List.filter_sublist
  have nod := (roleList e).sublist (sub.map role)
  have inc : (removed.map role).toFinset ⊆
      (univ : Finset Bool).image (Sum.inr (α:=Fin n)) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    have ok := (List.mem_filter.mp ha).2
    simp [P,body,forget] at ok
    have ok := of_decide_eq_true ok
    simp [role,ok.1]
    split_ifs <;> simp_all
  have u := (card_le_card inc).trans card_image_le
  rw [List.toFinset_card_of_nodup nod,List.length_map,card_univ,Fintype.card_bool] at u
  have v : (core xs).length + removed.length = xs.length :=
    lengthPartition P xs
  omega
#print axioms keyList
#print axioms keepLength
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
