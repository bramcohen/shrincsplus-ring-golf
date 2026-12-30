import Mathlib.Data.List.Basic

/-! ReaderIssueBuckets2752 §3. One cache entry stores the endpoint
and all links as a single record. The invariant applies to any
interleaving of owners, stops and resumptions. -/
namespace Uniform2752.Reuse.Mask.LogRows.Cache
set_option autoImplicit false
variable {I V : Type} [DecidableEq I] (reference : I → V)

def Live (state : I → Option V) := ∀ i v, state i = some v → v = reference i

def demand (state : I → Option V) (i : I) : V × (I → Option V) :=
  match state i with
  | some v => (v,state)
  | none => (reference i,fun j => if j = i then some (reference i) else state j)

theorem hit_or_store {s : I → Option V} (h : Live reference s) (i : I) :
    (demand reference s i).1 = reference i ∧ Live reference (demand reference s i).2 := by
  unfold demand
  cases e : s i with
  | some v => exact ⟨h i v e,h⟩
  | none =>
    refine ⟨rfl,?_⟩
    intro j v hv
    by_cases eq : j = i
    · subst j
      simpa using (show some v = some (reference i) by simpa using hv.symm)
    · exact h j v (by simpa [eq] using hv)

def serve (s : I → Option V) : List I → List V × (I → Option V)
  | [] => ([],s)
  | i :: xs =>
    let d := demand reference s i
    let t := serve d.2 xs
    (d.1 :: t.1,t.2)

theorem correct {s : I → Option V} (h : Live reference s) (xs : List I) :
    (serve reference s xs).1 = xs.map reference ∧ Live reference (serve reference s xs).2 := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,h⟩
  | cons i xs ih =>
    obtain ⟨eq,next⟩ := hit_or_store reference h i
    obtain ⟨tail,live⟩ := ih next
    exact ⟨congrArg₂ List.cons eq tail,live⟩

theorem resume {s : I → Option V} (h : Live reference s) (xs ys : List I) :
    (serve reference (serve reference s xs).2 ys).1 = ys.map reference :=
  (correct reference (correct reference h xs).2 ys).1

end Uniform2752.Reuse.Mask.LogRows.Cache
