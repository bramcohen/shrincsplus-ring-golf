import Uniform2754LatePrefixSplit

/-! Permuting a list of masks can always be realized by permuting the
underlying lane identities, even if several masks coincide. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
variable {I : Type}

theorem lift_perm (mask : I → ℕ) {a b : List ℕ} (h : List.Perm a b)
    (l : List I) (eq : l.map mask = a) :
    ∃ l' : List I, List.Perm l l' ∧ l'.map mask = b := by
  induction h generalizing l with
  | nil => exact ⟨l,.refl _,eq⟩
  | cons x _ ih =>
    cases l with
    | nil => contradiction
    | cons i l =>
      obtain ⟨rfl,tailEq⟩ := List.cons.inj eq
      obtain ⟨r,p,h⟩ := ih l tailEq
      exact ⟨i :: r,p.cons i,by rw [List.map_cons,h]⟩
  | swap x y t =>
    cases l with
    | nil => contradiction
    | cons i l =>
      cases l with
      | nil => simp at eq
      | cons j l =>
        simp only [List.map_cons,List.cons.injEq] at eq
        exact ⟨j :: i :: l,.swap j i l,by simp only [List.map_cons,eq.1,eq.2.1,eq.2.2]⟩
  | trans _ _ ih jh =>
    obtain ⟨m,p,h⟩ := ih l eq
    obtain ⟨r,q,g⟩ := jh m h
    exact ⟨r,p.trans q,g⟩

theorem sort_lanes (mask : I → ℕ) (l : List I) :
    ∃ r : List I, List.Perm l r ∧ r.map mask = (l.map mask).mergeSort :=
  lift_perm mask (List.mergeSort_perm _ _).symm l rfl

theorem partition_lanes [DecidableEq I] (mask : I → ℕ) (T : Finset I) (l : List I) :
    partitionMarks mask T l =
    ⟨(l.filter (· ∈ T)).map mask,(l.filter (· ∉ T)).map mask⟩ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i ∈ T <;> simp [partitionMarks,ih,keepMark,dropMark,h]

theorem compact_lanes (mask : I → ℕ) (l : List I) (hl : l.Nodup) :
    ∃ f : Fin (l.map mask).length ↪ I,
      (∀ i, mask (f i) = (l.map mask).get i) ∧ (∀ i, i ∉ Set.range f → i ∉ l) := by
  let g : Fin (l.map mask).length → I := fun i => l.get ⟨i.val,by simpa using i.isLt⟩
  have inj : Function.Injective g := by
    intro i j e
    exact Fin.ext (congrArg (@Fin.val l.length) (hl.get_inj_iff.mp e))
  refine ⟨⟨g,inj⟩,?_,?_⟩
  · intro i
    simp [g]
  · intro i off mem
    obtain ⟨u,rfl⟩ := List.mem_iff_get.mp mem
    exact off ⟨⟨u.val,by simp⟩,rfl⟩

#print axioms compact_lanes
#print axioms sort_lanes
#print axioms partition_lanes
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
