import Std

/-! SignLogHT3HeapReturn2752, reuse. The tested fields can be
projected out of the stored records. Search stops at COMPLETE. -/
namespace Alias29.U2752.Top.HeapReturn
set_option autoImplicit false

variable {α β : Type}

theorem skipped (p : α → Bool) (pre rest : List α) (miss : ∀ x ∈ pre, p x = false) :
    (pre ++ rest).findIdx? p = (rest.findIdx? p).map (fun i => pre.length + i) := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    have first := miss a List.mem_cons_self
    have later := ih (fun x h => miss x (List.mem_cons_of_mem _ h))
    rw [List.cons_append,List.findIdx?_cons,first,if_neg (by decide),later]
    cases rest.findIdx? p with
    | none => rfl
    | some i =>
      simp only [Option.map_some,List.length_cons]
      exact congrArg some (by omega)

theorem frozen_lookup (F extra : List α) (p : α → Bool) :
    ((F ++ extra).take F.length).findIdx? p = F.findIdx? p := by
  have e : (F ++ extra).take F.length = F := by
    induction F with
    | nil => rfl
    | cons a xs ih => rw [List.length_cons,List.cons_append,List.take_succ_cons,ih]
  rw [e]

theorem frozen_hit (pre : List α) (x : α) (rest extra : List α) (p : α → Bool)
    (miss : ∀ y ∈ pre, p y = false) (hit : p x = true) :
    let F := pre ++ x :: rest
    ((F ++ extra).take F.length).findIdx? p = some pre.length := by
  dsimp only
  rw [frozen_lookup, skipped p pre _ miss, List.findIdx?_cons,if_pos hit]
  simp

theorem frozen_miss (F extra : List α) (p : α → Bool)
    (miss : ∀ x ∈ F, p x = false) :
    ((F ++ extra).take F.length).findIdx? p = none := by
  rw [frozen_lookup]
  simpa using skipped p F [] miss

theorem lookup_project (F : List α) (encode : α → β) (p : α → Bool) (test : β → Bool)
    (eq : ∀ x ∈ F, test (encode x) = p x) :
    (F.map encode).findIdx? test = F.findIdx? p := by
  induction F with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.findIdx?_cons,List.findIdx?_cons,eq x List.mem_cons_self,
      ih (fun a ha => eq a (List.mem_cons_of_mem _ ha))]

end Alias29.U2752.Top.HeapReturn
