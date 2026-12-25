import LazyPairCounts

/-! A resumable lazy join. Each half-step requests one child entry and
compares it with the other child's buffer in arrival order. Keep the entire
last batch so a larger request can use its remaining pairs before reading
either child again. -/

open ShrincsGolfCandidate.Match

namespace Uniform2752.LazyPair

structure State (V : Type) where
  left : List V
  right : List V
  pairs : List (V × V)

variable {V R : Type} {N : ℕ}

def State.reads (a : State V) : ℕ := a.left.length + a.right.length

def State.output (a : State V) (t : ℕ) := a.pairs.take t

def State.pending (a : State V) (t : ℕ) := a.pairs.drop t

variable [DecidableEq R] (f : V → R) (p : Tape N V)

/-- Pull just one new entry. Only the already buffered entries of the
opposite child are compared with it. -/
def pull (s : Fin N) (a : State V) : State V :=
  if h : s.val % 2 = 0 then
    let x := p.1 ⟨s.val / 2, by omega⟩
    { a with left := a.left ++ [x]
             pairs := a.pairs ++ (a.right.filter (agrees f x)).map fun y => (x,y) }
  else
    let y := p.2 ⟨s.val / 2, by omega⟩
    { a with right := a.right ++ [y]
             pairs := a.pairs ++ (a.left.filter fun x => agrees f x y).map fun x => (x,y) }

/-- Request a cumulative total of `t` pairs, allowing at most the given
number of additional reads. Stop immediately on reaching the target. -/
def seek (t : ℕ) : ℕ → State V → State V
  | 0, a => a
  | k+1, a =>
    if a.pairs.length < t then
      if h : a.reads < N then seek t k (pull f p ⟨a.reads, h⟩ a) else a
    else a

def scan (t : ℕ) := seek f p t N ⟨[], [], []⟩

theorem seek_buffered {t : ℕ} (k : ℕ) (a : State V) (h : t ≤ a.pairs.length) :
    seek f p t k a = a := by
  cases k with
  | zero => rfl
  | succ k => rw [seek, if_neg (not_lt_of_ge h)]

theorem scan_zero : scan f p 0 = ⟨[], [], []⟩ :=
  seek_buffered _ _ _ _ (Nat.zero_le _)

/-- Reference state after exactly `s` reads, before any clipping. -/
def after (s : ℕ) : State V :=
  ⟨(List.ofFn p.1).take ((s+1)/2), (List.ofFn p.2).take (s/2), found f p s⟩

theorem after_reads {s : ℕ} (hs : s ≤ N) : (after f p s).reads = s := by
  simp only [State.reads, after, List.length_take, List.length_ofFn]
  omega

private theorem pull_after (s : ℕ) (hs : s < N) :
    pull f p ⟨s, hs⟩ (after f p s) = after f p (s+1) := by
  unfold pull after found
  rw [disc]
  unfold newp
  by_cases h : s % 2 = 0
  · have l : s/2 < (N+1)/2 := by omega
    simp only [h, ↓reduceDIte, ↓reduceIte, List.getElem?_ofFn, l,
      show (s+1+1)/2 = s/2+1 by omega, show (s+1)/2 = s/2 by omega,
      List.take_add_one, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
  · have r : s/2 < N/2 := by omega
    simp only [h, ↓reduceDIte, ↓reduceIte, List.getElem?_ofFn, r,
      show (s+1+1)/2 = s/2+1 by omega, show (s+1)/2 = s/2+1 by omega,
      List.take_add_one, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]

private theorem stop_le (t : ℕ) : Pair.used N t (labels f p) ≤ N :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

/-- Exact state even on a truncated execution. The current state may
come from any earlier request that stopped no later than this one. -/
theorem seek_after (t k : ℕ) {s : ℕ} (hs : s ≤ Pair.used N t (labels f p)) :
    seek f p t k (after f p s) = after f p (min (s+k) (Pair.used N t (labels f p))) := by
  induction k generalizing s with
  | zero => rw [seek, Nat.add_zero, min_eq_left hs]
  | succ k ih =>
    have bound := hs.trans (stop_le f p t)
    have count : (after f p s).pairs.length = Pair.cntP s (labels f p).1 (labels f p).2 :=
      found_length f p bound
    rw [seek, count]
    by_cases h : s < Pair.used N t (labels f p)
    · obtain ⟨hsN, short⟩ := (Pair.lt_used _).mp h
      have more : (after f p s).reads < N := (after_reads f p bound).trans_lt hsN
      rw [if_pos short, dif_pos more, show (⟨_, more⟩ : Fin N) = ⟨s, hsN⟩ from
        Fin.ext (after_reads f p bound), pull_after, ih h, show s+1+k = s+(k+1) by omega]
    · rw [show min (s+(k+1)) (Pair.used N t (labels f p)) = s by omega]
      split
      · rename_i short
        exact dif_neg fun more => h ((Pair.lt_used _).mpr
          ⟨(after_reads f p bound).symm.trans_lt more, short⟩)
      · rfl

theorem scan_eq (t : ℕ) : scan f p t = after f p (Pair.used N t (labels f p)) := by
  have start : after f p 0 = ⟨[], [], []⟩ := by simp [after, found, disc]
  simpa only [start, scan, Nat.zero_add, min_eq_right (stop_le f p t)] using
    seek_after f p t N (Nat.zero_le _)

theorem reads_eq (t : ℕ) : (scan f p t).reads = Pair.used N t (labels f p) := by
  rw [scan_eq, after_reads f p (stop_le f p t)]

/-- The two buffers give the exact demand on each child. -/
theorem demands (t : ℕ) :
    (scan f p t).left.length = ((scan f p t).reads + 1)/2 ∧
    (scan f p t).right.length = (scan f p t).reads/2 := by
  have := stop_le f p t
  rw [reads_eq, scan_eq]
  simp only [after, List.length_take, List.length_ofFn]
  omega

/-- What remains in the buffer after serving the first `t` pairs. -/
theorem pending_eq (t : ℕ) :
    (scan f p t).pending t = (found f p (Pair.used N t (labels f p))).drop t := by
  rw [scan_eq]
  rfl

/-- The returned prefix has discovery order, even on exhaustion. -/
theorem output_eq (t : ℕ) :
    (scan f p t).output t = (found f p N).take t := by
  rw [scan_eq]
  change (found f p (Pair.used N t (labels f p))).take t = _
  rcases (stop_le f p t).eq_or_lt with last | more
  · rw [last]
  · have enough : t ≤ (found f p (Pair.used N t (labels f p))).length := by
      rw [found_length f p more.le]
      exact le_of_not_gt fun short => (lt_irrefl _) ((Pair.lt_used _).mpr ⟨more, short⟩)
    obtain ⟨rest, eq⟩ := disc_prefix (agrees f) (List.ofFn p.1) (List.ofFn p.2) more.le
    change found f p (Pair.used N t (labels f p)) ++ rest = found f p N at eq
    rw [← eq, List.take_append_of_le_length enough]

theorem output_length (t : ℕ) :
    ((scan f p t).output t).length = min t (Pair.cntP N (labels f p).1 (labels f p).2) := by
  rw [output_eq, List.length_take, found_length f p le_rfl]

/-- A short output has spent both child lists and has no queued pairs. -/
theorem exhausted {t : ℕ} (h : ((scan f p t).output t).length < t) :
    (scan f p t).left = List.ofFn p.1 ∧ (scan f p t).right = List.ofFn p.2 ∧
      (scan f p t).pending t = [] := by
  rw [output_eq, List.length_take] at h
  have short : (found f p N).length < t := by omega
  rw [found_length f p le_rfl] at short
  have last : Pair.used N t (labels f p) = N := by
    refine (stop_le f p t).antisymm (le_of_not_gt fun more => ?_)
    exact (lt_irrefl _) ((Pair.lt_used _).mpr
      ⟨more, (Pair.cntP_mono more.le _ _).trans_lt short⟩)
  rw [scan_eq, last]
  simp [after, State.pending, List.drop_eq_nil_of_le (show (found f p N).length ≤ t by omega)]

/-- A higher demand starts with the same delivered pairs, including when
both demands end in the same batch. -/
theorem output_prefix {u t : ℕ} (h : u ≤ t) :
    (scan f p u).output u <+: (scan f p t).output t := by
  rw [output_eq, output_eq]
  simpa only [List.take_take, min_eq_left h] using List.take_prefix u ((found f p N).take t)

/-- Retain the buffers and use only the unread half-steps. No new read
is needed if the larger demand is already in the last batch. -/
theorem resume {u t : ℕ} (h : u ≤ t) :
    seek f p t (N - (scan f p u).reads) (scan f p u) = scan f p t := by
  have mono : Pair.used N u (labels f p) ≤ Pair.used N t (labels f p) := by
    apply Finset.card_le_card
    intro k hk
    obtain ⟨l, r⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨l, lt_of_lt_of_le r h⟩
  rw [reads_eq, scan_eq, scan_eq, seek_after f p _ _ mono,
    Nat.add_sub_of_le (stop_le f p u), min_eq_right (stop_le f p t)]

/-- Changing either unread suffix cannot affect any field of the result.
A caller only needs to supply the two lists actually requested. -/
theorem stable (q : Tape N V) (t : ℕ)
    (l : (List.ofFn q.1).take (((scan f p t).reads+1)/2) = (scan f p t).left)
    (r : (List.ofFn q.2).take ((scan f p t).reads/2) = (scan f p t).right) :
    scan f q t = scan f p t := by
  rw [reads_eq, scan_eq] at l r
  let k := Pair.used N t (labels f p)
  change (List.ofFn q.1).take ((k+1)/2) = (List.ofFn p.1).take ((k+1)/2) at l
  change (List.ofFn q.2).take (k/2) = (List.ofFn p.2).take (k/2) at r
  have equal {s : ℕ} (hs : s ≤ k) : found f q s = found f p s := by
    unfold found
    apply disc_local
    · exact take_shorter l (by omega)
    · exact take_shorter r (by omega)
  have iff {s : ℕ} (hs : s ≤ k) :
      s < Pair.used N t (labels f q) ↔ s < k := by
    have h := hs.trans (stop_le f p t)
    unfold k
    rw [Pair.lt_used, Pair.lt_used, ← found_length f q h, ← found_length f p h, equal hs]
  have stop : Pair.used N t (labels f q) = k :=
    le_antisymm (le_of_not_gt fun more => (lt_irrefl _) ((iff le_rfl).mp more))
      (le_of_not_gt fun less => (lt_irrefl _) ((iff less.le).mpr less))
  rw [scan_eq, scan_eq, stop]
  change after f q k = after f p k
  unfold after
  rw [l, r, equal le_rfl]

#print axioms seek_after
#print axioms reads_eq
#print axioms demands
#print axioms pending_eq
#print axioms output_eq
#print axioms output_length
#print axioms exhausted
#print axioms output_prefix
#print axioms resume
#print axioms stable

end Uniform2752.LazyPair
