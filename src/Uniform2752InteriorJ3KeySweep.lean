import Uniform2752InteriorJ3Accum

/-! The sweep of one key (InteriorLoadBound2752 section 5.1). Rows come with
decreasing lows; entries come with decreasing gaps. `sweep_spec`: the packed
accumulators gain, per column, the reference running maximum at each row's low
times the row's column weight. `sweepZ_spec`: the `i = 0` form, with the entry
whose gap is exactly the row's low. -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSievePacked

def sweepP (W NL : Nat) : List (Nat × List (Nat × Nat)) → List (Nat × List Nat) → List Nat →
    List (List Nat) → List (List Nat)
  | [], _, _, acc => acc
  | (low, ser) :: rows, gs, best, acc =>
    let best' := absorbP W NL best (gs.takeWhile fun e => decide (low ≤ e.1))
    sweepP W NL rows (gs.dropWhile fun e => decide (low ≤ e.1)) best' (addRow acc best' ser)

/-- The reference running maximum at `low`, lane `r`. -/
def refB (n : Nat) (LV : Nat → Nat → List Nat) (full : List (Nat × List Nat)) (r low : Nat) : List Nat :=
  ((full.filter fun e => decide (low ≤ e.1)).map (·.1)).foldl (fun acc g => vmax acc (LV r g))
    (List.replicate n 0)

theorem dropWhile_step {α : Type} (key : α → Nat) (low L : Nat) (hl : low ≤ L) : ∀ l : List α,
    (l.dropWhile fun e => decide (L ≤ key e)).dropWhile (fun e => decide (low ≤ key e)) =
      l.dropWhile fun e => decide (low ≤ key e) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : L ≤ key a
    · have h' : low ≤ key a := le_trans hl h
      simp only [List.dropWhile_cons, h, h', decide_true]; exact ih
    · simp [List.dropWhile_cons, h]

/-- Lows strictly decreasing below `L`. -/
def DescRows (L : Nat) (rows : List (Nat × List (Nat × Nat))) : Prop := Desc L (rows.map fun x => (x.1, 0)) = true

theorem sweep_spec (W V n C : Nat) (hW : 1 < W) (hV : V + 1 ≤ W) (R : List Nat)
    (LV : Nat → Nat → List Nat) (full : List (Nat × List Nat))
    (hdesc : full.Pairwise fun a b => b.1 < a.1)
    (hfull : ∀ e ∈ full, Packs W V n R e.2 fun r => LV r e.1) :
    ∀ (rows : List (Nat × List (Nat × Nat))) (L : Nat) (best : List Nat) (acc : List (List Nat))
      (S : Nat → Nat → Nat → Nat),
    DescRows L rows → Packs W V n R best (fun r => refB n LV full r L) → AccPacks W n C R acc S →
    AccPacks W n C R (sweepP W R.length rows (full.dropWhile fun e => decide (L ≤ e.1)) best acc)
      fun r col jj => S r col jj + (rows.map fun x => (refB n LV full r x.1).getD jj 0 * cntSum col x.2).sum := by
  intro rows
  induction rows with
  | nil => intro L best acc S _ _ h; simpa [sweepP] using h
  | cons x rows ih =>
    intro L best acc S hd hb ha
    obtain ⟨low, ser⟩ := x
    simp only [DescRows, List.map_cons, Desc, Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨hlow, hd⟩ := hd
    simp only [sweepP]
    set T := (full.dropWhile fun e => decide (L ≤ e.1)).takeWhile fun e => decide (low ≤ e.1)
    have hT : ∀ e ∈ T, Packs W V n R e.2 fun r => LV r e.1 := fun e he =>
      hfull e ((List.dropWhile_suffix _).subset ((List.takeWhile_prefix _).subset he))
    have hab := absorb_spec W V n hW hV R LV T best _ hb hT
    have eq : (fun r => (T.map (·.1)).foldl (fun acc g => vmax acc (LV r g)) (refB n LV full r L)) =
        fun r => refB n LV full r low := by
      funext r
      unfold refB
      rw [← List.foldl_append, ← List.map_append, filter_eq_takeWhile (·.1) L full hdesc,
        filter_eq_takeWhile (·.1) low full hdesc, ← takeWhile_step (·.1) L low hlow.le full hdesc]
    rw [eq] at hab
    have hacc := addRow_spec W V n C R _ _ hab ser acc S ha
    have := ih low _ _ _ hd hab hacc
    rw [dropWhile_step (fun e : Nat × List Nat => e.1) low L hlow.le full]
    convert this using 1
    funext r col jj
    simp only [List.map_cons, List.sum_cons]
    ring

def sweepZ (acc : List (List Nat)) (rows : List (Nat × List (Nat × Nat))) (full : List (Nat × List Nat)) :
    List (List Nat) :=
  rows.foldl (fun a x => match full.find? (fun e => e.1 == x.1) with
    | some e => addRow a e.2 x.2
    | none => a) acc

/-- The reference `i = 0` value at `low`, lane `r`. -/
def refZ (n : Nat) (LV : Nat → Nat → List Nat) (full : List (Nat × List Nat)) (r low : Nat) : List Nat :=
  match full.find? (fun e => e.1 == low) with
  | some e => LV r e.1
  | none => List.replicate n 0

theorem sweepZ_spec (W V n C : Nat) (R : List Nat) (LV : Nat → Nat → List Nat) (full : List (Nat × List Nat))
    (hfull : ∀ e ∈ full, Packs W V n R e.2 fun r => LV r e.1) :
    ∀ (rows : List (Nat × List (Nat × Nat))) (acc : List (List Nat)) (S : Nat → Nat → Nat → Nat),
    AccPacks W n C R acc S →
    AccPacks W n C R (sweepZ acc rows full)
      fun r col jj => S r col jj + (rows.map fun x => (refZ n LV full r x.1).getD jj 0 * cntSum col x.2).sum := by
  intro rows
  induction rows with
  | nil => intro acc S h; simpa [sweepZ] using h
  | cons x rows ih =>
    intro acc S h
    unfold sweepZ
    simp only [List.foldl_cons]
    have step : AccPacks W n C R
        (match full.find? (fun e => e.1 == x.1) with | some e => addRow acc e.2 x.2 | none => acc)
        fun r col jj => S r col jj + (refZ n LV full r x.1).getD jj 0 * cntSum col x.2 := by
      unfold refZ
      split
      · next e he =>
        exact addRow_spec W V n C R e.2 _ (hfull e (List.mem_of_find?_eq_some he)) x.2 acc S h
      · convert h using 1
        funext r col jj
        have z : (List.replicate n 0).getD jj 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
        rw [z]; simp
    have := ih _ _ step
    unfold sweepZ at this
    convert this using 1
    funext r col jj
    simp only [List.map_cons, List.sum_cons]
    ring

end Uniform2752InteriorJ3
