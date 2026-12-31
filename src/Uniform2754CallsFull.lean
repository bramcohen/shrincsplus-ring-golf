import Mathlib.Data.List.FinRange
import Uniform2754CallsSlots
namespace Uniform2754.Calls
private theorem grouped {α β : Type} (xs : List α) (f : α → List β)
  (key : α → Nat) (tag : β → Nat)
  (once : (xs.map key).Nodup) (localOnce : ∀ a, (f a).Nodup)
  (field : ∀ a b, b ∈ f a → tag b = key a) : (xs.flatMap f).Nodup := by
 induction xs with
 | nil => simp
 | cons a xs ih =>
   rw [List.map_cons,List.nodup_cons] at once
   rw [List.flatMap_cons,List.nodup_append]
   refine ⟨localOnce a,ih once.2,?_⟩
   intro x hx y hy eq
   subst y
   obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hy
   exact once.1 (List.mem_map.mpr ⟨c,hc,(field c x hm).symm.trans (field a x hx)⟩)
def rowCalls (a : Layer) : List Slot :=
 (List.range a.sites).flatMap fun i => pack a.depth i a.steps a.entries
private theorem fields (a : Layer) (x : Slot) (hx : x ∈ rowCalls a) :
  x.depth = a.depth ∧ x.site < a.sites ∧ x.entry < a.entries ∧ x.step < a.steps := by
 obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hx
 obtain ⟨d,s,e,t⟩ := pack_fields h
 exact ⟨d,by rw [s]; exact List.mem_range.mp hi,e,t⟩
def full (ls : List Layer) (h : (ls.map Layer.depth).Nodup) : Trace ls where
 calls := ls.flatMap rowCalls
 valid := by
  intro x hx
  obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp hx
  exact ⟨l,hl,fields l x hm⟩
 once := by
  refine grouped _ _ _ Slot.depth h ?_ (fun a b hb => (fields a b hb).1)
  intro a
  exact grouped _ _ id Slot.site (by simp [List.nodup_range]) (fun _ => pack_once ..)
   (fun _ _ hb => (pack_fields hb).2.1)
theorem fixed_unique (w : Width) : ((fixed w).map Layer.depth).Nodup := by
 cases w <;> decide +kernel
def indices (n : Nat) (h : n ≤ 722181) : List (Fin 722181) :=
 List.ofFn fun i : Fin n => ⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩
theorem indices_once (n : Nat) (h : n ≤ 722181) :
  ((indices n h).map Fin.val).Nodup := by
 rw [indices,List.map_ofFn]
 change (List.ofFn (@Fin.val n)).Nodup
 exact List.nodup_ofFn_ofInjective (fun _ _ e => Fin.ext e)
#print axioms indices_once
end Uniform2754.Calls
