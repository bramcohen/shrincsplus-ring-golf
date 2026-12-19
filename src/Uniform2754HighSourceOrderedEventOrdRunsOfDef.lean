import Uniform2754HighSourceOrderedEventOrdChainCoord
/-!
The run lengths of a slice, canonical definition (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

Conventions (documented as requested):
* A slice `S : Finset Site` is read in chain coordinates `cc`, around the 2049-cycle `ZMod 2049`: `S.image cc`.
* A RUN of `P : Finset (ZMod 2049)` is a maximal block `c, c+1, ..., c+n-1` of elements of `P`.  A run STARTS at `c` when `c ∈ P` and `c - 1 ∉ P` (`startsOf P`).
* `runLen P c` is the length of the block starting at `c` (counted by a fuel recursion, at most `2049` steps).
* STARTING CONVENTION: the runs are listed by increasing `ZMod.val` of their starting chain value, i.e. in the order `0, 1, ..., 2048` of the first element (`startVals`, `runsOfZ`).  Hence the list is canonical; a rotation of the cycle changes it only by a cyclic shift.
* `runsOf S` : `some (run lengths)` for every `S` except the full cycle; the EMPTY set gives `some []` (no runs; it is an admissible slice of the gas); the FULL cycle gives `none` (it has no start: one run closed on itself, no empty separating site).
* The admissibility predicate `AllGe k l` ("every run has length at least `k`") is a separate predicate (not built in), `k = 2` for the next slice, `k = 1` for the current.

Statements here: `mem_startsOf`, `runLenAux_mem` (the block is in `P`), `runLen_not_mem` (the element after the block is NOT in `P`, when `P` is not the full cycle), `runLen_pos` (a start has a run of length `>= 1`), `mem_startVals`, `startVals_nodup`, `runsOf_empty`, `runsOf_univ`.
Sum of the lengths, separation and rotation invariance are the next pieces.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def startsOf (P : Finset (ZMod 2049)) : Finset (ZMod 2049) := P.filter (fun c => c - 1 ∉ P)

theorem mem_startsOf {P : Finset (ZMod 2049)} {c : ZMod 2049} : c ∈ startsOf P ↔ c ∈ P ∧ c - 1 ∉ P := by
  unfold startsOf
  simp [Finset.mem_filter]

/-- Length of the block of `P` starting at `c`, counted with fuel `n`. -/
def runLenAux (P : Finset (ZMod 2049)) (c : ZMod 2049) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if c ∈ P then 1 + runLenAux P (c + 1) n else 0

def runLen (P : Finset (ZMod 2049)) (c : ZMod 2049) : ℕ := runLenAux P c 2049

theorem runLenAux_le (P : Finset (ZMod 2049)) : ∀ (n : ℕ) (c : ZMod 2049), runLenAux P c n ≤ n := by
  intro n
  induction n with
  | zero => intro c; simp [runLenAux]
  | succ n ih =>
    intro c
    unfold runLenAux
    split_ifs with h
    · have := ih (c + 1); omega
    · omega

theorem runLenAux_mem (P : Finset (ZMod 2049)) : ∀ (n : ℕ) (c : ZMod 2049) (i : ℕ),
    i < runLenAux P c n → c + (i : ZMod 2049) ∈ P := by
  intro n
  induction n with
  | zero => intro c i h; simp [runLenAux] at h
  | succ n ih =>
    intro c i h
    unfold runLenAux at h
    split_ifs at h with hc
    · cases i with
      | zero => simpa using hc
      | succ j =>
        have h2 := ih (c + 1) j (by omega)
        have e : c + ((j + 1 : ℕ) : ZMod 2049) = c + 1 + (j : ZMod 2049) := by push_cast; ring
        rw [e]; exact h2
    · omega

theorem runLenAux_not_mem (P : Finset (ZMod 2049)) : ∀ (n : ℕ) (c : ZMod 2049),
    runLenAux P c n < n → c + (runLenAux P c n : ZMod 2049) ∉ P := by
  intro n
  induction n with
  | zero => intro c h; omega
  | succ n ih =>
    intro c h
    unfold runLenAux at h ⊢
    split_ifs at h ⊢ with hc
    · have h2 := ih (c + 1) (by omega)
      have e : c + ((1 + runLenAux P (c + 1) n : ℕ) : ZMod 2049) = c + 1 + (runLenAux P (c + 1) n : ZMod 2049) := by
        push_cast; ring
      rw [e]; exact h2
    · simpa using hc

theorem runLen_mem {P : Finset (ZMod 2049)} {c : ZMod 2049} {i : ℕ} (h : i < runLen P c) :
    c + (i : ZMod 2049) ∈ P :=
  runLenAux_mem P 2049 c i h

theorem runLen_lt_of_ne_univ {P : Finset (ZMod 2049)} (hP : P ≠ Finset.univ) (c : ZMod 2049) :
    runLen P c < 2049 := by
  by_contra hcon
  have hle := runLenAux_le P 2049 c
  have heq : runLenAux P c 2049 = 2049 := by unfold runLen at hcon; omega
  apply hP
  refine Finset.eq_univ_of_forall fun y => ?_
  have hi : (y - c).val < runLen P c := by
    have := ZMod.val_lt (y - c)
    unfold runLen; omega
  have := runLen_mem hi
  simpa using this

theorem runLen_not_mem {P : Finset (ZMod 2049)} (hP : P ≠ Finset.univ) (c : ZMod 2049) :
    c + (runLen P c : ZMod 2049) ∉ P :=
  runLenAux_not_mem P 2049 c (runLen_lt_of_ne_univ hP c)

theorem runLen_pos {P : Finset (ZMod 2049)} {c : ZMod 2049} (h : c ∈ P) : 1 ≤ runLen P c := by
  unfold runLen runLenAux
  simp [h]

/-- The starting values (as natural numbers `0..2048`) of the runs, in increasing order. -/
def startVals (P : Finset (ZMod 2049)) : List ℕ :=
  (List.range 2049).filter (fun v => decide ((v : ZMod 2049) ∈ startsOf P))

theorem mem_startVals {P : Finset (ZMod 2049)} {v : ℕ} :
    v ∈ startVals P ↔ v < 2049 ∧ (v : ZMod 2049) ∈ startsOf P := by
  unfold startVals
  simp [List.mem_filter, List.mem_range]

theorem startVals_nodup (P : Finset (ZMod 2049)) : (startVals P).Nodup :=
  (List.nodup_range).filter _

/-- The run lengths of `P`, by increasing starting value. -/
def runsOfZ (P : Finset (ZMod 2049)) : List ℕ :=
  (startVals P).map (fun v => runLen P (v : ZMod 2049))

/-- The slice is the full cycle (stated without any decision procedure). -/
def IsFull (S : Finset Site) : Prop := ∀ x : Site, x ∈ S

/-- The run lengths of a slice, in chain coordinates; `none` for the full cycle.  The instance is `Classical.propDecidable`,
so nothing ever evaluates a `Finset` over the 2049 sites. -/
def runsOf (S : Finset Site) : Option (List ℕ) :=
  @ite _ (IsFull S) (Classical.propDecidable _) none (some (runsOfZ (S.image cc)))

/-- Every run has length at least `k` (a predicate, not a built-in restriction). -/
def AllGe (k : ℕ) (l : List ℕ) : Prop := ∀ n ∈ l, k ≤ n

theorem runsOf_of_full {S : Finset Site} (h : IsFull S) : runsOf S = none := by
  unfold runsOf
  exact @if_pos _ (Classical.propDecidable _) h _ _ _

theorem runsOf_of_not_full {S : Finset Site} (h : ¬ IsFull S) : runsOf S = some (runsOfZ (S.image cc)) := by
  unfold runsOf
  exact @if_neg _ (Classical.propDecidable _) h _ _ _

theorem startVals_empty : startVals ∅ = [] := by
  unfold startVals
  rw [List.filter_eq_nil_iff]
  intro v _
  simp [startsOf]

theorem runsOfZ_empty : runsOfZ ∅ = [] := by
  unfold runsOfZ
  rw [startVals_empty]
  exact List.map_nil

theorem not_isFull_empty : ¬ IsFull (∅ : Finset Site) := by
  intro h
  exact Finset.notMem_empty _ (h 0)

theorem runsOf_empty : runsOf ∅ = some [] := by
  rw [runsOf_of_not_full not_isFull_empty, Finset.image_empty, runsOfZ_empty]

theorem runsOf_univ : runsOf Finset.univ = none :=
  runsOf_of_full (fun x => Finset.mem_univ x)

theorem allGe_nil (k : ℕ) : AllGe k [] := by
  intro n hn; simp at hn

#print axioms mem_startsOf
#print axioms runLenAux_le
#print axioms runLenAux_mem
#print axioms runLenAux_not_mem
#print axioms runLen_mem
#print axioms runLen_lt_of_ne_univ
#print axioms runLen_not_mem
#print axioms runLen_pos
#print axioms mem_startVals
#print axioms startVals_nodup
#print axioms runsOf_of_full
#print axioms runsOf_of_not_full
#print axioms startVals_empty
#print axioms runsOfZ_empty
#print axioms not_isFull_empty
#print axioms runsOf_empty
#print axioms runsOf_univ
#print axioms allGe_nil
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
