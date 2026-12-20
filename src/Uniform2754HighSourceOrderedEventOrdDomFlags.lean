import Uniform2754HighSourceOrderedEventOrdDomPar

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000


structure Data where
  c : Coord
  u : ℝ
  xi : ℝ
  lam : ℝ
  ks : ℝ
  kt : ℝ
  base : Coord → ℝ
  source : Finset Coord
  target : Finset Coord

structure Flags where
  older : Prop
  last : Prop
  seen : Prop
  hit : Prop

variable (d : Data) (P : Finset Coord)

def selected (x : Coord) := par x ∈ P

def visited (n : ℕ) := ((win d.c n).image par) ∩ P

def flags (n : ℕ) : Flags :=
  ⟨selected P (d.c+n-2), selected P (d.c+n-1), (visited d P n).Nonempty,
    ∃ v ∈ visited d P n, v ∈ d.source⟩

def nextFlags (s : Flags) (x : Coord) (b : Prop) : Flags :=
  ⟨s.last, b, b ∨ s.seen, (b ∧ par x ∈ d.source) ∨ s.hit⟩

def fee (s : Flags) (x : Coord) (b : Prop) :=
  (if b ∧ par x ∈ d.source ∧ ¬s.hit then d.xi else 1) *
    (if b then (if s.older then 1 else d.lam) * d.ks else 1)

def price (n : ℕ) :=
  bonus d.xi d.source (visited d P n) *
    ∏ x ∈ win d.c n, factor d.lam (fun _ => d.ks) P (par x)

theorem visit_next (n : ℕ) (v : Coord) :
    v ∈ visited d P (n+1) ↔
      (v = par (d.c+n) ∧ selected P (d.c+n)) ∨ v ∈ visited d P n := by
  simp only [visited, win_right, image_insert, mem_inter, mem_insert, selected]
  grind

theorem hit_next (n : ℕ) :
    (∃ v ∈ visited d P (n+1), v ∈ d.source) ↔
      (selected P (d.c+n) ∧ par (d.c+n) ∈ d.source) ∨ (flags d P n).hit := by
  simp only [visit_next, flags, or_and_right, exists_or, and_assoc, exists_eq_left]

theorem flags_next (n : ℕ) :
    flags d P (n+1) = nextFlags d (flags d P n) (d.c+n) (selected P (d.c+n)) := by
  have h : (visited d P (n+1)).Nonempty ↔ selected P (d.c+n) ∨ (visited d P n).Nonempty := by
    simp only [Finset.Nonempty, visit_next, exists_or, exists_eq_left]
  have he : d.c + ((n+1 : ℕ) : Coord) - 2 = d.c + n - 1 := by rw [Nat.cast_succ]; ring
  unfold flags nextFlags
  rw [he, show d.c + ((n+1 : ℕ) : Coord) - 1 = d.c+n by
    rw [Nat.cast_succ, ← add_assoc, add_sub_cancel_right], h, hit_next]
  rfl

theorem price_next {n : ℕ} (hn : n < 2049) :
    price d P (n+1) = price d P n * fee d (flags d P n) (d.c+n) (selected P (d.c+n)) := by
  have h : bonus d.xi d.source (visited d P (n+1)) =
      bonus d.xi d.source (visited d P n) *
      (if selected P (d.c+n) ∧ par (d.c+n) ∈ d.source ∧ ¬(flags d P n).hit
       then d.xi else 1) := by
    unfold bonus
    simp only [hit_next, flags]
    by_cases hs : ∃ v ∈ visited d P n, v ∈ d.source <;> simp [hs]
  unfold price fee
  rw [h, win_right, prod_insert (fresh d.c hn)]
  simp only [factor, flags, selected, par_back]
  ring

theorem all_visited : visited d P 2049 = P := by
  have h : (univ : Finset Coord).image par = univ := by
    exact eq_univ_of_forall fun x => mem_image.mpr ⟨_,mem_univ _,par_left x⟩
  rw [visited, win_full, h, univ_inter]

#print axioms price_next
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder
