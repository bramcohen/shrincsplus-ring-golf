import Uniform2752InteriorBandRemnant

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset
set_option autoImplicit false


def gapWalk (s : ℕ) : List Arc → ℕ
  | [] => 128-s
  | x :: xs => (lo x - s) + gapWalk (hi x) xs

theorem limits : ∀ x ∈ arcs, lo x ≤ hi x ∧ hi x ≤ 128 := by decide +kernel

theorem gap_count (xs : List Arc) (s : ℕ)
    (valid : ∀ x ∈ xs, x ∈ arcs)
    (inc : xs.Pairwise fun x y => lo x < lo y ∧ hi x < hi y)
    (start : ∀ x ∈ xs, s ≤ hi x) :
    gapWalk s xs = (Ico s 128 \ covered xs.toFinset).card := by
  induction xs generalizing s with
  | nil => simp [gapWalk,covered]
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp inc
    obtain ⟨lh,top⟩ := limits x (valid x (by simp))
    have sh := start x (by simp)
    have eq : Ico s 128 \ covered (x::xs).toFinset =
        Ico s (lo x) ∪ (Ico (hi x) 128 \ covered xs.toFinset) := by
      ext z
      have outside (hz : z ∈ covered xs.toFinset) : lo x < z := by
        obtain ⟨y,hy,mem⟩ := mem_biUnion.mp hz
        exact (first y (List.mem_toFinset.mp hy)).1.trans_le (mem_Ico.mp mem).1
      rw [List.toFinset_cons,covered,biUnion_insert]
      change z ∈ Ico s 128 \ (cells x ∪ covered xs.toFinset) ↔ _
      simp only [mem_sdiff,mem_union,mem_Ico,cells]
      by_cases hz : z ∈ covered xs.toFinset
      · have := outside hz
        simp [hz]; omega
      simp [hz]; omega
    have dis : Disjoint (Ico s (lo x)) (Ico (hi x) 128 \ covered xs.toFinset) := by
      refine disjoint_left.mpr fun z hz hz' => ?_
      exact (mem_Ico.mp hz).2.not_ge (lh.trans (mem_Ico.mp (mem_sdiff.mp hz').1).1)
    rw [gapWalk,eq,card_union_of_disjoint dis,Nat.card_Ico,
      ih _ (fun y hy => valid y (by simp [hy])) tail (fun y hy => (first y hy).2.le)]

theorem gap_exact {xs : List Arc} (h : Enumerated xs) :
    gapWalk 0 xs = (missing xs.toFinset).card := by
  rw [gap_count xs 0 h.valid h.increasing (by simp),missing,Nat.Ico_zero_eq_range]

structure Cursor where
  left : ℕ
  right : ℕ
  prior : ℕ
  zero : Bool

def start : Cursor := ⟨0,0,0,false⟩

def Cursor.accept (c : Cursor) (x : Arc) : Prop :=
  x ∈ arcs ∧ c.left ≤ lo x ∧ c.right ≤ hi x ∧ c.prior ≤ lo x ∧
    (c.zero = true → x.1 ≠ 0)

def Cursor.next (c : Cursor) (x : Arc) : Cursor :=
  ⟨lo x+1,hi x+1,c.right,c.zero || decide (x.1 = 0)⟩

def Walk (c : Cursor) : List Arc → Prop
  | [] => True
  | x :: xs => c.accept x ∧ Walk (c.next x) xs

private theorem advance {S : Finset Arc} (m : Minimal S) (valid : S ⊆ arcs)
    (unique : SingleZero S) (xs : List Arc) (c : Cursor)
    (sub : ∀ x ∈ xs, x ∈ S)
    (sort : xs.Pairwise fun x y => lo x < lo y ∧ hi x < hi y)
    (next : ∀ x ∈ xs, c.accept x)
    (skip : ∀ y ∈ xs.tail, c.right ≤ lo y) :
    Walk c xs := by
  induction xs generalizing c with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨inc,ord⟩ := List.pairwise_cons.mp sort
    have first := next x (by simp)
    have hx := sub x (by simp)
    have tail (y) (hy : y ∈ xs) := sub y (by simp [hy])
    refine ⟨first,ih _ tail ord ?_ ?_⟩
    · intro y hy
      have e := inc y hy
      refine ⟨valid (tail y hy),e.1,e.2,skip y hy,?_⟩
      intro h eq
      simp only [Cursor.next,Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with a|a
      · exact (next y (by simp [hy])).2.2.2.2 a eq
      exact e.1.ne (congrArg lo (unique x hx y (tail y hy) a eq))
    · cases xs with
      | nil => simp
      | cons y ys =>
        intro z hz
        exact m.skip hx (tail y (by simp)) (tail z (by simp [show z ∈ ys from hz]))
          (inc y (by simp)).1 ((List.pairwise_cons.mp ord).1 z hz).1

theorem walk {S : Finset Arc} (m : Minimal S) (valid : S ⊆ arcs)
    (unique : SingleZero S) : Walk start (ordered S) :=
  advance m valid unique _ _ (fun _ h => mem_ordered.mp h) m.sorted
    (fun x hx => ⟨valid (mem_ordered.mp hx),by simp [start]⟩) (by simp [start])

end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
