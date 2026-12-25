import Uniform2753DigitCount

/-!
The four rows in docs/archive/Uniform2753Frozen.md. The last nine chains absorb
pairs in three tiers, following the schedule in shrincs.golf commit 7f158394
(submission/ShrincsGolfCandidate/S54F/Fold.lean, lines 32–90). The first
plain digit of HT3 has width 42. Count starts against each chain's own width.

The screen is a selection rule for signing and key generation. It leaves both the
word space used for packing and the verifier's coverage test unchanged.
-/

namespace Uniform2753.CountScreen
open Finset

structure Row where
  plain : ℕ
  width : ℕ
  cuts : ℕ
  target : ℕ

def layer : ℕ → Row
  | 0 => ⟨12, 54, 0, 436⟩
  | 1 => ⟨13, 43, 0, 396⟩
  | 2 => ⟨12, 54, 0, 434⟩
  | _ => ⟨13, 43, 1, 397⟩

namespace Row
variable (r : Row)

def front : Digits r.plain := fun i => if i.val < r.cuts then r.width - 1 else r.width
def back : Digits 9 := fun _ => r.width
def widths := Fin.append r.front r.back
abbrev Word := Digits (r.plain + 9)
def pairs := (r.plain + 1) / 2

def offset (i : ℕ) :=
  (if r.pairs = 6 then [0,2,3,5,1,4,0,2,4] else [0,2,4,5,1,3,0,3,6]).getD i 0

def delay (i : ℕ) := if i < 4 then 0 else if i < 6 then 2 else 3
def swap (i : ℕ) := if i = 5 ∨ i = 7 then 1 else 0

/-- Pair visited by absorbing chain i at depth j, counting from the top. -/
def schedule (i : Fin 9) (j : ℕ) :=
  let t := delay i
  if j < t then
    if t = 3 ∧ j = 0 then r.pairs + 2
    else r.pairs + (j - (t - 2) + swap i) % 2
  else (r.offset i + (j - t)) % r.pairs

/-- Shortest prefix visiting p. A value of width denotes an unreachable pair. -/
def cap (p : ℕ) : Digits 9 := fun i =>
  let t := delay i
  if p < r.pairs then t + (p + r.pairs - r.offset i) % r.pairs + 1
  else if t = 0 then r.width
  else if p = r.pairs + 2 then if t = 2 then r.width else 1
  else t - 1 + (p - r.pairs + swap i) % 2

def rules := (List.range (r.pairs + 3)).map r.cap

def Valid (d : r.Word) := (∀ i, d i < r.widths i) ∧ (∑ i, d i) = r.target
def Covers (d : r.Word) := ∀ p < r.pairs + 3, Hits r.plain (r.cap p) d
def Screened (d : r.Word) := r.Valid d ∧ r.Covers d ∧ starts r.widths d ≤ 2

instance (d : r.Word) : Decidable (r.Screened d) := by
  unfold Screened Valid Covers
  infer_instance

def start (d : r.Word) (i : Fin (r.plain + 9)) := r.widths i - 1 - d i

theorem starts_eq_zero_count {d : r.Word} (h : r.Valid d) :
    starts r.widths d = (univ.filter fun i => r.start d i = 0).card := by
  apply congrArg Finset.card
  refine filter_congr fun i _ => ?_
  have := h.1 i
  unfold start
  omega

def Visits (d : r.Word) := ∀ p < r.pairs + 3, ∃ i : Fin 9,
  ∃ j < d (Fin.natAdd r.plain i), r.schedule i j = p

/-- Check only the first visit and the lower bound for every visit. -/
def FirstVisits := ∀ p < r.pairs + 3, ∀ i : Fin 9,
  (r.cap p i < r.width → 0 < r.cap p i ∧ r.schedule i (r.cap p i - 1) = p) ∧
  ∀ j < r.width - 1, r.schedule i j = p → r.cap p i ≤ j + 1

instance : Decidable r.FirstVisits := by unfold FirstVisits; infer_instance

theorem covers_iff_visits (hf : r.FirstVisits) {d : r.Word} (h : r.Valid d) :
    r.Covers d ↔ r.Visits d := by
  have bound (i : Fin 9) : d (Fin.natAdd r.plain i) < r.width := by
    simpa only [widths, Fin.append_right, back] using h.1 (Fin.natAdd r.plain i)
  constructor
  · intro hc p hp
    obtain ⟨i, hi⟩ := hc p hp
    obtain ⟨pos, hit⟩ := (hf p hp i).1 (lt_of_le_of_lt hi (bound i))
    exact ⟨i, r.cap p i - 1, by omega, hit⟩
  · intro hv p hp
    obtain ⟨i, j, hj, hit⟩ := hv p hp
    exact ⟨i, le_trans ((hf p hp i).2 j (by have := bound i; omega) hit) hj⟩

end Row

set_option maxHeartbeats 3500000 in
theorem firstVisits : ∀ l < 4, (layer l).FirstVisits := by decide +kernel

/-- Characterization in terms of the actual pair visits and chain starts. -/
theorem screened_iff {l : ℕ} (hl : l < 4) (d : (layer l).Word) :
    (layer l).Screened d ↔ (layer l).Valid d ∧ (layer l).Visits d ∧
      (univ.filter fun i => (layer l).start d i = 0).card ≤ 2 := by
  unfold Row.Screened
  refine and_congr_right fun h => ?_
  rw [(layer l).covers_iff_visits (firstVisits l hl) h, (layer l).starts_eq_zero_count h]

/-- A valid, covering HT3 word where counting only the uncut top (42) misses a start. -/
theorem cut_matters :
    ∃ d : (layer 3).Word, (layer 3).Valid d ∧ (layer 3).Covers d ∧
      (univ.filter fun i => d i = 42).card ≤ 2 ∧ ¬ (layer 3).Screened d := by
  refine ⟨fun i => [41,42,42,32,30,30,30,30,30,30,30,0,0,0,0,0,0,0,0,0,0,30].getD i 0, ?_⟩
  unfold Row.Screened Row.Valid Row.Covers
  decide +kernel

#print axioms firstVisits
#print axioms screened_iff
#print axioms cut_matters
end Uniform2753.CountScreen
