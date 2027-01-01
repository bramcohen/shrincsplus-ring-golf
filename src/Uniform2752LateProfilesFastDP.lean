import Uniform2754ChainLateProofDecode

/-! # Compact zero-table `shapeCount` & `shapeBound` replacing `Uniform2754ChainLateProofProfiles` (C5b)

Generalizes the divide-and-conquer binary-interval DP (`Uniform2754WorkerClassEightWideSound`)
to all `h ≤ 11` and `m ≤ 30`, computing `sweepArr : Array ℕ` (`12` entries) with zero table
literals and proving `shapeBound` structurally via `LateCount.general`.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Cover Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry

set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 10000

private def lookup (r : ℤ) (f : ℤ → ℕ) : ℕ :=
  match r with
  | .ofNat 0 => f 0
  | .ofNat (n + 1) => f (.ofNat (n + 1))
  | .negSucc n => f (.negSucc n)

private theorem lookup_eq (r : ℤ) (f : ℤ → ℕ) : lookup r f = f r := by
  cases r with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

private abbrev RowH := ℤ → ℤ → ℕ

private def stepH (h : ℕ) (next : RowH) (l r : ℤ) : ℕ :=
  (if r = size h then 1 else 0) + radix *
    ((List.range h).map fun i =>
      if Cover.legal h l r i then
        lookup (R h i (tile h r i).2) (next r) % radix ^ 30
      else 0).sum

private def blockH (h : ℕ) : ℕ → ℤ → RowH → RowH
  | 0, lo, next => fun l r => if lo < r then next l r else stepH h next l r
  | n + 1, lo, next =>
    let mid := lo + 2 ^ n
    let upper := blockH h n mid next
    fun l r => if mid ≤ r then upper l r else blockH h n lo upper l r

private def sweepH (h : ℕ) : ℕ := blockH h h 0 (fun _ _ => 1) (-1) 0

private def ValidH (h : ℕ) (lo : ℤ) (row : RowH) : Prop :=
  ∀ l r, lo ≤ r → r ≤ size h → row l r = packed h l r 31

private theorem stepH_valid (h : ℕ) (hh : h ≤ 11) (l r : ℤ) {next : RowH}
    (hv : ValidH h (r + 1) next) :
    stepH h next l r = packed h l r 31 := by
  rw [stepH, join h l r hh, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine congrArg (fun x => (if r = size h then 1 else 0) + radix * x) ?_
  apply sum_congr rfl
  intro i _
  by_cases e : Cover.legal h l r i
  · rw [if_pos e, if_pos e, lookup_eq, hv r (R h i (tile h r i).2) (by have := e.2.2; omega)
      (min_le_left _ _)]
  · rw [if_neg e, if_neg e]

private theorem blockH_valid (h : ℕ) (hh : h ≤ 11) (n : ℕ) (lo : ℤ) (next : RowH)
    (hv : ValidH h (lo + 2 ^ n) next) : ValidH h lo (blockH h n lo next) := by
  induction n generalizing lo next with
  | zero =>
    simp only [pow_zero] at hv
    intro l r hr hr'
    rw [blockH]
    dsimp only
    split
    · exact hv l r (by omega) hr'
    · have he : r = lo := by omega
      subst r
      exact stepH_valid h hh l lo hv
  | succ n ih =>
    rw [pow_succ] at hv
    have hu : ValidH h (lo + 2 ^ n) (blockH h n (lo + 2 ^ n) next) := by
      apply ih
      rwa [show lo + 2 ^ n + 2 ^ n = lo + 2 ^ n * 2 by omega]
    intro l r hr hr'
    rw [blockH]
    dsimp only
    split
    · exact hu l r (by omega) hr'
    · exact ih lo _ hu l r hr hr'

private theorem terminalH_valid (h : ℕ) : ValidH h (0 + (2 : ℤ) ^ h) (fun _ _ => 1) := by
  intro l r hr hr'
  have hsz : (size h : ℤ) = (2 : ℤ) ^ h := by simp [size]
  have he : r = size h := le_antisymm hr' (by omega)
  subst r
  have hn (i : ℕ) : ¬ Cover.legal h l (size h) i :=
    fun e => (not_lt_of_ge (min_le_left _ _)) e.2.2
  rw [recurrence h l (size h) 30]
  simp [hn]

private theorem sweepH_eq (h : ℕ) (hh : h ≤ 11) : sweepH h = packed h (-1) 0 31 :=
  blockH_valid h hh h 0 (fun _ _ => 1) (terminalH_valid h) (-1) 0 le_rfl
    (by simp [size]; positivity)

private def sweepArr : Array ℕ :=
  Array.ofFn fun (h : Fin 12) => sweepH h.val

def shapeCount (h m : ℕ) : ℕ :=
  if hh : h < 12 then
    digit (sweepArr[h]'(by rw [sweepArr, Array.size_ofFn]; exact hh)) m
  else 0

theorem shapeBound (h m : ℕ) (_lo : 2 ≤ h) (hh : h ≤ 11) (hm : m ≤ 30) :
    (templates h m).card ≤ shapeCount h m := by
  have hlt : h < 12 := by omega
  have heq : shapeCount h m = digit (packed h (-1) 0 31) m := by
    simp only [shapeCount, dif_pos hlt, sweepArr, Array.getElem_ofFn, sweepH_eq h hh]
  rw [heq]
  exact general h m hh hm

#print axioms shapeBound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
