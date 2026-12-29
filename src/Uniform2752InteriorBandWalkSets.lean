import Uniform2752InteriorBandArcWalk

/-! A finite reference for the interval recursion. Each branch
starts with a distinct arc, including when endpoints tie. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

def choices (c : Cursor) := arcs.filter c.accept

def paths (c : Cursor) : ℕ → Finset (List Arc)
  | 0 => {[]}
  | n+1 => insert [] ((choices c).biUnion fun x =>
      (paths (c.next x) n).image (List.cons x))

theorem mem_paths {xs : List Arc} {c : Cursor} {n : ℕ} :
    xs ∈ paths c n ↔ Walk c xs ∧ xs.length ≤ n := by
  induction n generalizing c xs with
  | zero => cases xs <;> simp [paths,Walk]
  | succ n ih =>
    cases xs with
    | nil => simp [Walk,paths]
    | cons x xs =>
      rw [paths,mem_insert,mem_biUnion,Walk,List.length_cons]
      constructor
      · rintro h
        obtain ⟨y,hy,h⟩ := h.resolve_left (by simp)
        obtain ⟨l,hl,e⟩ := mem_image.mp h
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        exact ⟨⟨(mem_filter.mp hy).2,(ih.mp hl).1⟩,Nat.succ_le_succ (ih.mp hl).2⟩
      rintro ⟨⟨a,w⟩,len⟩
      exact Or.inr ⟨x,mem_filter.mpr ⟨a.1,a⟩,mem_image.mpr
        ⟨xs,ih.mpr ⟨w,Nat.le_of_succ_le_succ len⟩,rfl⟩⟩

theorem paths_sum (c : Cursor) (n : ℕ) (f : List Arc → ℕ) :
    ∑ l ∈ paths c (n+1), f l =
      f [] + ∑ x ∈ choices c, ∑ l ∈ paths (c.next x) n, f (x :: l) := by
  rw [paths,sum_insert (by simp),sum_biUnion]
  · congr 1
    exact sum_congr rfl fun x _ => sum_image fun _ _ _ _ h => (List.cons.inj h).2
  intro x _ y _ ne
  refine disjoint_left.mpr fun _ hx hy => ?_
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,eq⟩ := mem_image.mp hy
  exact ne (List.cons.inj eq).1.symm

theorem arcs_size : arcs.card = 69 := by decide +kernel

theorem length_ordered (S : Finset Arc) : (ordered S).length = S.card := by
  simp [ordered]

theorem ordered_path {S : Finset Arc} (m : Minimal S) (valid : S ⊆ arcs)
    (unique : SingleZero S) : ordered S ∈ paths start 69 :=
  mem_paths.mpr ⟨walk m valid unique,by rw [length_ordered,← arcs_size]; exact card_le_card valid⟩

#print axioms ordered_path
#print axioms paths_sum
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
