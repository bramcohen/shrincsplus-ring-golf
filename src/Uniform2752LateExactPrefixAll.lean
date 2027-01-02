import Alias29Alphabet
import Alias29HeavySum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Uniform2754ChainLateProofProfile
import Uniform2754HighSourceFrame
import Uniform2754HighSourceScale
import Uniform2754HighSourceTurnExact
import Uniform2754LateExactPrefixFold
import Uniform2754LatePrefixBalance
import Uniform2754LatePrefixBits
import Uniform2754LatePrefixBranch
import Uniform2754LatePrefixCalendar
import Uniform2754LatePrefixDecode
import Uniform2754LatePrefixInitial
import Uniform2754LatePrefixLast
import Uniform2754LatePrefixLegal
import Uniform2754LatePrefixPairPrice
import Uniform2754LatePrefixRankPrice
import Uniform2754LatePrefixRankTicket
import Uniform2754LatePrefixRanks
import Uniform2754LatePrefixRebate
import Uniform2754LatePrefixSites
import Uniform2754LatePrefixThin
import Uniform2754LatePrefixTrace
import Uniform2754LatePrefixTraceCensus
import Uniform2754LatePrefixTurns

/-! # Bundled exact-count prefix modules (`Uniform2752LateExactPrefixAll`, C4a)
Topological 1-file bundle of the 119 pure-code `Uniform2754LateExact*` modules
(excluding `Uniform2754LateExactPrefixFold`, already in `src/`), zero tables. -/

section -- Uniform2754LateExactPrefixModes
/-! Average the three fresh bits before charging a continuation. The
continuation may depend on service, departure or joining, but the identity
holds for either value of the previous target bit. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open PairPrice

def pairMode (a c d : Bool) : ℕ :=
  match mode a c d with
  | .service => 0
  | .leave => 1
  | .join => 2

def modeWeight (pending rebate : Bool) (m : ℕ) : ℕ :=
  if pending then
    if m == 0 then (if rebate then 3 else 12) else (if rebate then 1 else 3)
  else 4

def sumBits (f : Bool → ℚ) := f false + f true

theorem pair_average (a rebate : Bool) (f : ℕ → ℚ) :
    (sumBits fun c => sumBits fun d => sumBits fun e =>
      (charge rebate a c d e : ℚ) * f (pairMode a c d)) / 8 =
      ((List.range 3).map fun m => (modeWeight true rebate m : ℚ) / 4 * f m).sum := by
  have range : List.range 3 = [0,1,2] := by decide
  rw [range]
  cases a <;> cases rebate <;>
    norm_num [sumBits,charge,delta,pairMode,mode,priorFee,modeWeight] <;> ring

theorem pending_join (a c d : Bool) :
    pairMode a c d = 2 ↔ delta a a d c = 0 := by
  revert a c d
  decide +kernel

theorem pending_service (a c d : Bool) :
    pairMode a c d = 0 ↔ c = a := by
  revert a c d
  decide +kernel

/-- A pending rebate applies only to the outer release. -/
theorem pair_fees (a c d e : Bool) :
    charge false a c d e = charge true a c d e * priorFee (delta a (!a) e c) := by
  simp [charge]

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixSlots
/-! Charge a group of slots by allowing a bounded number to have stale
observations. The second helper of a pair uses the same bound on a
smaller pool. No independence of slot classes is needed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset
variable {I : Type}

theorem group_bound (s : Finset I) (old : I → Prop) [DecidablePred old]
    (f : I → ℕ) {hi lo cap : ℕ} (le : lo ≤ hi)
    (all : ∀ i ∈ s, f i ≤ hi) (fresh : ∀ i ∈ s, ¬old i → f i ≤ lo)
    (few : (s.filter old).card ≤ cap) :
    ∑ i ∈ s, f i ≤
      if s.card ≤ cap then s.card * hi else cap*hi + (s.card-cap)*lo := by
  split
  · simpa using sum_le_sum all
  · rename_i big
    have part (i : I) (h : i ∈ s) : f i ≤ lo + (if old i then hi-lo else 0) := by
      split
      · have := all i h
        omega
      · rename_i no
        have := fresh i h no
        omega
    calc
      _ ≤ ∑ i ∈ s, (lo + if old i then hi-lo else 0) := sum_le_sum part
      _ = s.card * lo + (s.filter old).card * (hi-lo) := by
        rw [sum_add_distrib, ←sum_filter]
        simp
      _ ≤ s.card * lo + cap * (hi-lo) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ few) _
      _ = cap*hi + (s.card-cap)*lo := by
        rw [Nat.mul_sub, Nat.sub_mul]
        have := Nat.mul_le_mul_left cap le
        have := Nat.mul_le_mul_right lo (Nat.le_of_not_ge big)
        omega

theorem point_mono (u date dist : ℕ) (v : Bool) :
    point u date dist true ≤ point u date dist v := by
  cases v
  · unfold point
    simp only [Bool.true_or, ↓reduceIte, max_eq_left (Nat.zero_le _)]
    exact le_max_left _ _
  · exact le_rfl

def State.stale (s : State) (_r : Row) := s.group

theorem total_bound (s : State) (r : Row) (t date dist : ℕ) (a : Bool)
    (pool : Finset I) (old : I → Prop) [DecidablePred old] (f : I → ℕ)
    (all : ∀ i ∈ pool, f i ≤ point r.width date dist (a && t < r.start))
    (fresh : a = true → ∀ i ∈ pool, ¬old i → f i ≤ point r.width date dist true)
    (few : a = true → (pool.filter old).card ≤ s.stale r) :
    ∑ i ∈ pool, f i ≤ s.total r t a date dist pool.card := by
  cases a
  · simpa [State.total] using sum_le_sum all
  · simpa [State.total, State.stale] using
      group_bound pool old f (point_mono _ _ _ _) all (fresh rfl) (few rfl)

theorem ordered_pairs [DecidableEq I] (p q : Finset I) (f g : I → ℕ)
    {a b : ℕ} (first : ∑ i ∈ p, f i ≤ a) (second : ∀ i ∈ p, ∑ j ∈ q.erase i, g j ≤ b) :
    ∑ i ∈ p, ∑ j ∈ q.erase i, f i * g j ≤ a*b := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ first)
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [←mul_sum]
  exact Nat.mul_le_mul_left _ (second i hi)

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixPool
/-! Counted lanes consist of the busy lanes and those with an
observation strictly after the last reset. Only idle lanes can be
activated, and the stale cap applies to every subpool of fresh lanes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset
variable {n : ℕ} {r : Row} {s : State} {t : ℕ}

def phase (r : Row) (t : ℕ) := if t < r.start then 0 else r.start

def book (z : ℕ) (B : Finset (Fin n)) (d : Fin n → ℕ) :=
  B ∪ univ.filter fun i => z < d i

def pool (C B : Finset (Fin n)) (fresh : Bool) := if fresh then univ \ C else C \ B

def staleSet (C : Finset (Fin n)) (d : Fin n → ℕ) := (univ \ C).filter fun i => 0 < d i

structure Inventory (r : Row) (t : ℕ) (s : State) (B : Finset (Fin n)) (d : Fin n → ℕ) : Prop where
  lanes : r.lanes = n
  busy : s.busy = B.card
  count : s.count = (book (phase r t) B d).card
  few : (staleSet (book (phase r t) B d) d).card ≤ s.stale r

variable {B C : Finset (Fin n)} {d : Fin n → ℕ} {a : Bool} {i : Fin n}

theorem mem_book {z : ℕ} : i ∈ book z B d ↔ i ∈ B ∨ z < d i := by simp [book]

theorem book_sub (z : ℕ) (B : Finset (Fin n)) (d : Fin n → ℕ) : B ⊆ book z B d :=
  fun _ hi => mem_book.mpr (.inl hi)

theorem pool_size (h : Inventory r t s B d) (a : Bool) :
    (pool (book (phase r t) B d) B a).card = s.slots r a := by
  cases a
  · simp only [pool,State.slots,Bool.false_eq_true,if_false,h.count,h.busy,
      card_sdiff_of_subset (book_sub _ _ _)]
  · simp [pool,State.slots,h.lanes,h.count,card_sdiff_of_subset (subset_univ _)]

theorem booked_age (mem : i ∈ pool (book (phase r t) B d) B false) :
    phase r t < d i := by
  obtain ⟨inBook,off⟩ := mem_sdiff.mp mem
  exact (mem_book.mp inBook).resolve_left off

theorem pool_rates (h : Inventory r t s B d)
    (sub : C ⊆ pool (book (phase r t) B d) B a) (date dist : ℕ) :
    ∑ i ∈ C, point r.width date dist (d i == 0) ≤ s.total r t a date dist C.card := by
  apply total_bound s r t date dist a C (fun i => 0 < d i)
  · intro i hi
    by_cases e : (a && decide (t < r.start)) = true
    · obtain ⟨rfl,lt⟩ : a = true ∧ t < r.start := by simpa using e
      have off := (mem_sdiff.mp (sub hi)).2
      have z : d i = 0 := by
        have := mt mem_book.mpr off
        simp [phase,lt] at this
        omega
      simp [z,lt]
    · rw [Bool.eq_false_iff.mpr e]
      cases (d i == 0)
      · exact le_rfl
      · exact point_mono _ _ _ _
  · intro _ i _ no
    rw [show d i = 0 by omega]
    exact le_rfl
  · rintro rfl
    exact le_trans (card_le_card (filter_subset_filter _ sub)) h.few

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixReset
/-! At the recent-window boundary only busy lanes remain counted.
The other lanes that were ever used are covered by the stored group. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset
variable {n t : ℕ} {r : Row} {s : State} {B : Finset (Fin n)} {d : Fin n → ℕ}

def entryPhase (r : Row) (t : ℕ) := if t ≤ r.start then 0 else r.start

structure Entry (r : Row) (t : ℕ) (s : State) (B : Finset (Fin n)) (d : Fin n → ℕ) : Prop where
  lanes : r.lanes = n
  busy : s.busy = B.card
  count : s.count = (book (entryPhase r t) B d).card
  few : (staleSet (book (entryPhase r t) B d) d).card ≤ s.stale r
  time : ∀ i, d i ≤ t

theorem group_size (r : Row) (s : State) :
    min r.lanes (s.count - s.busy) ≤ (s.reset r r.start).stale r := by
  simp only [State.stale,State.reset,if_true]
  omega

theorem Entry.reset (h : Entry r t s B d) : Inventory r t (s.reset r t) B d := by
  by_cases e : t = r.start
  · subst t
    have eq : book (phase r r.start) B d = B := by
      ext i
      simp [mem_book,phase,not_lt.mpr (h.time i)]
    have old : s.count = (book 0 B d).card := by simpa [entryPhase] using h.count
    refine ⟨h.lanes,?_,?_,?_⟩
    · simpa [State.reset,State.busy] using h.busy
    · simp only [State.reset,if_true,eq,h.busy]
    · rw [eq]
      refine le_trans ?_ (group_size r s)
      rw [old,h.busy,h.lanes,←card_sdiff_of_subset (book_sub 0 B d)]
      apply le_min
      · simpa using (card_le_univ (staleSet B d))
      · apply card_le_card
        intro i hi
        obtain ⟨hb,hd⟩ := mem_filter.mp hi
        exact mem_sdiff.mpr ⟨mem_book.mpr (.inr hd),(mem_sdiff.mp hb).2⟩
  · have p : phase r t = entryPhase r t := by unfold phase entryPhase; split_ifs <;> omega
    rw [State.reset,if_neg e]
    exact ⟨h.lanes,h.busy,p.symm ▸ h.count,by rw [p]; exact h.few⟩

theorem phase_next (r : Row) (t : ℕ) : entryPhase r (t+1) = phase r t := by
  unfold entryPhase phase
  split_ifs <;> omega

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixLinear
/-! Separate the transition list of a source state from its incoming
integer weight. Rounding occurs only after multiplication by this weight. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact

def scaleMove (w : Nat) (v : Move) := {v with weight := w * v.weight}

theorem scale_activate (r : Row) (t : Nat) (s : State) (i next w b : Nat) (a : Bool) :
    activate r t s i next (w*b) a = (activate r t s i next b a).map (scaleMove w) := by
  unfold activate
  dsimp only
  split
  · rfl
  generalize (if t < r.start then t else t - r.start) = age
  rw [List.map_append]
  congr 1
  · split <;> simp [scaleMove,Nat.mul_assoc]
  · split
    · rw [List.map_flatMap]
      apply congrArg (fun f => List.flatMap f [false,true])
      funext c
      split <;> simp [scaleMove,Nat.mul_assoc]
    · rfl

theorem scale_moves (r : Row) (t : Nat) (s : State) (i w b mode : Nat) :
    moves r t s i (w*b) mode = (moves r t s i b mode).map (scaleMove w) := by
  unfold moves
  dsimp only
  rw [Nat.mul_assoc]
  split
  · split <;> rfl
  rw [List.map_append]
  congr 1
  · split <;> rfl
  · rw [List.map_flatMap]
    apply congrArg (fun f => List.flatMap f [false,true])
    funext c
    exact scale_activate _ _ _ _ _ _ _ _

abbrev Transition := Marks × Move

def expand (r : Row) (t : Nat) (source : State) : List Transition :=
  let s := source.reset r t
  let anon := s.center - s.marks.active.length
  (splitMarks s.marks.active).flatMap fun split =>
    let m := { split with retired := split.retired ++ s.marks.retired }
    (List.range (anon+1)).flatMap fun a =>
      let i := a + m.active.length
      if t == r.last && i != s.center then [] else
      (List.range (if s.pending then 3 else 1)).flatMap fun mode =>
        (moves r t s i (choose anon a) mode).map (fun v => (m,v))

def applyTransition (price : Price) (r : Row) (t : Nat) (source : State) (w : Nat)
    (d : Transition) := emit price r t (source.reset r t) d.1 (scaleMove w d.2)

theorem edges_expand (price : Price) (r : Row) (t : Nat) (s : State) (w : Nat) :
    edges price r t (s,w) = (expand r t s).flatMap (applyTransition price r t s w) := by
  unfold edges expand
  dsimp only
  rw [List.flatMap_assoc]
  apply congrArg (fun f => List.flatMap f _)
  funext m
  rw [List.flatMap_assoc]
  apply congrArg (fun f => List.flatMap f _)
  funext a
  split
  · rfl
  rw [List.flatMap_assoc]
  apply congrArg (fun f => List.flatMap f _)
  funext mode
  rw [scale_moves, List.flatMap_map, List.flatMap_map]
  rfl

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixFoldLaw
/-! State aggregation preserves every linear valuation. A per-state
one-step inequality suffices for the complete forward computation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact

def value (f : State → ℚ) (l : Layer) : ℚ :=
  (l.map fun v => (v.2 : ℚ) * f v.1).sum

theorem value_cons (f : State → ℚ) (v : State × Nat) (l : Layer) :
    value f (v :: l) = v.2 * f v.1 + value f l := by
  simp [value]

theorem value_combine (f : State → ℚ) (l : Layer) (v : State × Nat) :
    value f (combine l v) = v.2 * f v.1 + value f l := by
  cases l with
  | nil => rfl
  | cons u l =>
    obtain ⟨s,w⟩ := u
    rw [combine]
    split
    · rename_i e
      rw [value_cons, value_cons]
      simp only [Nat.cast_add, e]
      ring
    · exact value_cons _ _ _

theorem value_fold (f : State → ℚ) (l acc : Layer) :
    value f (l.foldl combine acc) = value f l + value f acc := by
  induction l generalizing acc with
  | nil => simp [value]
  | cons v l ih =>
    rw [List.foldl_cons, ih, value_combine, value_cons]
    ring

theorem value_collect (f : State → ℚ) (l : Layer) :
    value f (collect l) = value f l := by
  unfold collect
  rw [value_fold, show value f [] = 0 from rfl, add_zero]
  exact ((List.mergeSort_perm _ _).map (fun v : State × Nat => (v.2 : ℚ) * f v.1)).sum_eq

theorem value_edges {f g : State → ℚ} {step : State × Nat → Layer}
    (l : Layer) (bound : ∀ v ∈ l, v.2 * f v.1 ≤ value g (step v)) :
    value f l ≤ value g (l.flatMap step) := by
  induction l with
  | nil => exact le_rfl
  | cons v l ih =>
    rw [value_cons, List.flatMap_cons]
    have plus (a b : Layer) : value g (a ++ b) = value g a + value g b := by
      simp [value]
    rw [plus]
    exact add_le_add (bound v (by simp)) (ih fun u h => bound u (List.mem_cons_of_mem _ h))

def terminal (r : Row) (a h m : Nat) (s : State) : ℚ :=
  if compatible r s a h m then 1 else 0

theorem value_terminal (r : Row) (a h m : Nat) (l : Layer) (z : Nat) :
    ((l.foldl (fun acc v => if compatible r v.1 a h m then acc+v.2 else acc) z : Nat) : ℚ) =
      z + value (terminal r a h m) l := by
  induction l generalizing z with
  | nil => simp [value]
  | cons v l ih =>
    rw [List.foldl_cons, ih, value_cons]
    by_cases e : compatible r v.1 a h m <;> simp [terminal,e,add_assoc]

theorem forward (price : Price) (r : Row) (a h m : Nat) (f : Nat → State → ℚ)
    (last : f (r.last+1) = terminal r a h m)
    (step : ∀ t ≤ r.last, ∀ v ∈ layers price r t,
      v.2 * f t v.1 ≤ value (f (t+1)) (edges price r t v)) :
    value (f 0) (initial r) ≤ (numerator price r a h m : ℚ) := by
  have go (t : Nat) (le : t ≤ r.last+1) :
      value (f 0) (initial r) ≤ value (f t) (layers price r t) := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [layers, value_collect]
      exact (ih (by omega)).trans (value_edges _ (step t (by omega)))
  have endBound := go (r.last+1) le_rfl
  rw [last] at endBound
  unfold numerator
  rw [value_terminal, Nat.cast_zero, zero_add]
  exact endBound

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixRound
/-! Arithmetic of the integer prefix fold. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact

theorem choose_eq (n i : ℕ) : choose n i = n.choose i := by
  induction i with
  | zero => simp [choose]
  | succ i ih =>
    unfold choose at *
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        ←Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos i)]

theorem ceilDiv_spec (a : ℕ) {d : ℕ} (hd : 0 < d) :
    a ≤ ceilDiv a d * d ∧ ceilDiv a d * d < a+d := by
  have h := Nat.mod_add_div (a+d-1) d
  have e := Nat.mod_lt (a+d-1) hd
  unfold ceilDiv
  rw [Nat.mul_comm]
  omega

theorem ceilDiv_bound (a : ℕ) {d : ℕ} (hd : 0 < d) :
    (a : ℚ) / d ≤ (ceilDiv a d : ℚ) := by
  apply (div_le_iff₀ (by positivity : (0:ℚ) < d)).mpr
  exact_mod_cast (ceilDiv_spec a hd).1

theorem fixed_bound (a b : ℕ) {d : ℕ} (hd : 0 < d) (hb : 0 < b) :
    (a : ℚ) / d ≤ (ceilDiv (a*b) d : ℚ) / b := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (ceilDiv_spec (a*b) hd).1

theorem initial_bound (u n k : ℕ) (hu : 0 < u) :
    (n.choose k : ℚ) * ((u-1 : ℕ) : ℚ)^(n-k) / (u : ℚ)^n ≤
    (ceilDiv (2^256 * choose n k * (u-1)^(n-k)) (u^n) : ℚ) / 2^256 := by
  rw [choose_eq, Nat.mul_assoc, Nat.mul_comm (2^256)]
  exact_mod_cast
    fixed_bound (n.choose k * (u-1)^(n-k)) (2^256) (d:=u^n) (by positivity) (by positivity)

theorem emit_bound (a d p : ℕ) :
    (a : ℚ) / 2^d * ((p : ℚ) / unit) ≤
      (ceilDiv (a*p) (2^(d+48)) : ℚ) := by
  rw [div_mul_div_comm, unit, pow_add]
  exact_mod_cast
    ceilDiv_bound (a*p) (d:=2^d*2^48) (by positivity)

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixStep
/-! Each rational step is bounded by the integer implementation on
every nonnegative continuation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact

def updated (t : ℕ) (s : State) (m : Marks) (v : Move) :=
  m.update s.center (2^(t%4)) v.check

def closing (r : Row) (t : ℕ) := t%4 == 3 || t == r.last

def target (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move) : State :=
  let flags := if t >= r.start && (v.extra || (t >= r.block && (s.center != 0 || v.fresh)))
    then s.flags ||| flag r t else s.flags
  ⟨v.center,s.count + v.added,v.pending,flags,s.group,
    if closing r t then {} else (updated t s m v).sort⟩

def multiplier (price : Price) (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move) : ℚ :=
  let x := updated t s m v
  if closing r t then (price t (t == r.last) (x.active ++ x.retired) : ℚ) / unit else 1

def amount (price : Price) (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move) : ℚ :=
  v.weight / (2:ℚ)^v.shift * multiplier price r t s m v

theorem amount_nn (price : Price) (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move) :
    0 ≤ amount price r t s m v := by
  unfold amount multiplier
  dsimp only
  split <;> positivity

theorem value_emit (price : Price) (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move)
    (f : State → ℚ) (nn : ∀ z, 0 ≤ f z) :
    amount price r t s m v * f (target r t s m v) ≤ value f (emit price r t s m v) := by
  unfold emit
  split
  · rename_i h
    simp [amount,h,value]
  dsimp only
  rw [value_cons, show value f [] = 0 from rfl, add_zero]
  apply mul_le_mul_of_nonneg_right _ (nn _)
  unfold amount multiplier
  dsimp only
  unfold closing
  split
  · exact emit_bound _ _ _
  · rw [mul_one, ←Nat.cast_ofNat (R:=ℚ) (n:=2), ←Nat.cast_pow]
    exact ceilDiv_bound _ (by positivity)

def stepValue (price : Price) (r : Row) (t : ℕ) (source : State)
    (f : State → ℚ) (d : Transition) : ℚ :=
  let s := source.reset r t
  amount price r t s d.1 d.2 * f (target r t s d.1 d.2)

theorem transition_bound (price : Price) (r : Row) (t : ℕ) (s : State)
    (w : ℕ) (d : Transition) (f : State → ℚ) (nn : ∀ z, 0 ≤ f z) :
    w * stepValue price r t s f d ≤ value f (applyTransition price r t s w d) := by
  refine le_trans (le_of_eq ?_) (value_emit price r t (s.reset r t) d.1 (scaleMove w d.2) f nn)
  let u := s.reset r t
  change (w : ℚ) * ((d.2.weight / (2 : ℚ)^d.2.shift * multiplier price r t u d.1 d.2) *
      f (target r t u d.1 d.2)) =
    ((↑(w*d.2.weight) : ℚ) / (2 : ℚ)^d.2.shift * multiplier price r t u d.1 d.2) *
      f (target r t u d.1 d.2)
  rw [Nat.cast_mul, ←mul_assoc, ←mul_assoc, ←mul_div_assoc]

def step (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State) :=
  ((expand r t s).map (stepValue price r t s f)).sum

theorem step_nn (price : Price) (r : Row) (t : ℕ) (f : State → ℚ)
    (nn : ∀ z, 0 ≤ f z) (s : State) : 0 ≤ step price r t f s := by
  apply List.sum_nonneg
  intro v hv
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
  exact mul_nonneg (amount_nn _ _ _ _ _ _) (nn _)

theorem step_bound (price : Price) (r : Row) (t : ℕ) (s : State) (w : ℕ)
    (f : State → ℚ) (nn : ∀ z, 0 ≤ f z) :
    w * step price r t f s ≤ value f (edges price r t (s,w)) := by
  rw [edges_expand,step]
  induction expand r t s with
  | nil => simp [value]
  | cons d l ih =>
    have plus (a b : Layer) : value f (a ++ b) = value f a + value f b := by
      simp [value]
    rw [List.map_cons,List.sum_cons,mul_add,List.flatMap_cons,plus]
    exact add_le_add (transition_bound price r t s w d f nn) ih

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixInventory
/-! An activation adds precisely the newly counted lanes. New pending
pairs count immediately even though they are observed a date later. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset
variable {n t : ℕ} {r : Row} {s : State} {B N A T : Finset (Fin n)} {d : Fin n → ℕ}

def observedAt (t : ℕ) (d : Fin n → ℕ) (T : Finset (Fin n)) (i : Fin n) :=
  if i ∈ T then t+1 else d i

theorem book_next {z : ℕ} (le : z ≤ t) (cover : N ∪ T = B ∪ A) :
    book z N (observedAt t d T) = book z B d ∪ A := by
  ext i
  have h := Finset.ext_iff.mp cover i
  simp only [mem_book,mem_union,observedAt] at h ⊢
  by_cases e : i ∈ T
  · rw [if_pos e]
    have up : z < t+1 := by omega
    tauto
  · rw [if_neg e]
    tauto

theorem stale_next {C : Finset (Fin n)} (sub : B ⊆ C) (cover : N ∪ T = B ∪ A) :
    staleSet (C ∪ A) (observedAt t d T) ⊆ staleSet C d := by
  intro i hi
  obtain ⟨e,old⟩ := mem_filter.mp hi
  obtain ⟨all,no⟩ := mem_sdiff.mp e
  have off : i ∉ T := by
    intro h
    have hit : i ∈ N ∪ T := mem_union.mpr (.inr h)
    rw [cover] at hit
    exact no (mem_union.mpr ((mem_union.mp hit).imp_left (@sub i)))
  rw [observedAt,if_neg off] at old
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨all,fun h => no (mem_union.mpr (.inl h))⟩,old⟩

theorem Inventory.advance (h : Inventory r t s B d) (time : ∀ i, d i ≤ t)
    (m : Marks) (v : Move) (cover : N ∪ T = B ∪ A)
    (busy : v.center + 2*v.pending.toNat = N.card)
    (added : v.added = (A \ book (phase r t) B d).card) :
    Entry r (t+1) (target r t s m v) N (observedAt t d T) := by
  have le : phase r t ≤ t := by unfold phase; split <;> omega
  refine ⟨h.lanes,busy,?_,?_,?_⟩
  · rw [phase_next,book_next le cover]
    change s.count + v.added = _
    rw [h.count,added]
    have sub : book (phase r t) B d ⊆ book (phase r t) B d ∪ A := subset_union_left
    have eq := card_sdiff_add_card_eq_card sub
    rw [union_sdiff_left] at eq
    exact (Nat.add_comm _ _).trans eq
  · rw [phase_next,book_next le cover]
    exact le_trans (card_le_card (stale_next (book_sub _ _ _) cover)) h.few
  · intro i
    unfold observedAt
    split
    · exact le_rfl
    · exact Nat.le_succ_of_le (time i)

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixObserve
/-! Busy lanes are active or pending. A single use adds an observation
now, and a pair adds two pending positions for the next date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n}

def waiting (tr : Trace n j) (t : ℕ) := univ.filter fun i => pending tr i t

def singles (tr : Trace n j) (t : ℕ) := univ.filter fun i => singleAt tr i t

def busy (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  active k x y tr t ∪ waiting tr t

def touched (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  busy k x y tr t ∪ singles tr t

def newUses (tr : Trace n j) (t : ℕ) := singles tr t ∪ waiting tr (t+1)

def observed (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) (i : Fin n) :=
  lastObs (central k x y i) (logAt tr i) t

theorem mem_active :
    i ∈ active k x y tr t ↔ live (central k x y i) (logAt tr i) t :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem mem_touched :
    i ∈ touched k x y tr t ↔ seen (central k x y i) (logAt tr i) (t+1) := by
  simp only [touched,busy,mem_active,waiting,singles,mem_union,mem_filter,mem_univ,true_and,
    seen,live,logAt]
  tauto

theorem observed_next (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :
    observed k x y tr (t+1) = observedAt t (observed k x y tr t) (touched k x y tr t) := by
  funext i
  unfold observed observedAt lastObs
  rw [finalDate]
  by_cases h : i ∈ touched k x y tr t
  · rw [if_pos h,if_pos (mem_touched.mp h)]
  · rw [if_neg h,if_neg (mt mem_touched.mpr h)]

theorem active_next :
    i ∈ active k x y tr (t+1) ↔ i ∈ touched k x y tr t ∧ central k x y i (t+1) := by
  rw [mem_touched]
  exact mem_active

theorem observation_cover (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :
    busy k x y tr (t+1) ∪ touched k x y tr t = busy k x y tr t ∪ newUses tr t := by
  ext i
  have sub : i ∈ active k x y tr (t+1) → i ∈ touched k x y tr t :=
    fun h => (active_next.mp h).1
  simp only [newUses,touched,busy,mem_union] at sub ⊢
  tauto

theorem waiting_zero (tr : Trace n j) : waiting tr 0 = ∅ := by simp [waiting,pending]

theorem active_zero (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) :
    active k x y tr 0 = univ.filter (fun i => Event.owner k (y i) = Event.owner k x) := by
  ext i
  simp only [active,mem_filter,live,seen,true_and,mem_univ]
  change (⟨(Event.owner k (y i)).val,_⟩ : Site) = ⟨(Event.owner k x).val,_⟩ ↔ _
  simp only [Fin.ext_iff]

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixAvoid
/-! Previously busy lanes can move only a small distance at their
next exposure. They cannot supply a new pair on that date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n}

theorem pending_small (h : Legal k x y tr) (hit : pending tr i t) :
    ¬central k x y i t ∧
    ∃ d : ℤ, shifted ((Event.path k x).site (t+1)) ((Event.path k (y i)).site (t+1)) d ∧
      d.natAbs ≤ 4 := by
  obtain ⟨u,p,z,rfl,choice,rfl⟩ := hit
  obtain ⟨off,serve⟩ := (h.double u p choice).2 z
  refine ⟨pendingDifferent _ _ _ off serve,_,pendingChild _ _ _ _ off serve,?_⟩
  have bd (c : Bool) : c.toNat ≤ 1 := by cases c <;> decide
  have := bd ((Event.path k x).dir u.val)
  have := bd ((Event.path k x).dir (u.val+1))
  have := bd ((Event.path k (y (p z))).dir (u.val+1))
  have := bd z
  omega

theorem pair_not_busy (h : Legal k x y tr) (u : Fin j) (p : Bool → Fin n)
    (choice : tr u = some (.inr p)) (z : Bool) :
    p z ∉ busy k x y tr u.val := by
  obtain ⟨stay,use⟩ := h.double u p choice
  obtain ⟨off,serve⟩ := use z
  have diff := pendingDifferent _ _ z off serve
  intro mem
  rcases mem_union.mp mem with act|wait
  · exact diff (stay _ act)
  · obtain ⟨d,site,small⟩ := (pending_small h (mem_filter.mp wait).2).2
    have nz : d ≠ 0 := by
      intro e
      apply diff
      apply Fin.ext
      unfold shifted Geometry.same at site
      omega
    have far := pairDistance (Event.path k x) u.val z off serve d site nz
    split at far <;> omega

theorem pair_injective (h : Legal k x y tr) (u : Fin j) (p : Bool → Fin n)
    (choice : tr u = some (.inr p)) : Function.Injective p := by
  have use := (h.double u p choice).2
  have ne : p false ≠ p true := by
    intro eq
    apply pairDistinct _ (use false).1 (use false).2 (use true).2
    rw [eq]
  intro a b e
  cases a <;> cases b
  · rfl
  · exact (ne e).elim
  · exact (ne e.symm).elim
  · rfl

theorem busy_disjoint (h : Legal k x y tr) (t : ℕ) :
    Disjoint (active k x y tr t) (waiting tr t) := by
  apply disjoint_left.mpr
  intro i hi hw
  exact (pending_small h (mem_filter.mp hw).2).1 (mem_active.mp hi).2

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixUses
/-! Read the pool of newly activated lanes from the current action
and identify the pending lanes at the next date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n}

theorem singles_iff : i ∈ singles tr t ↔ ∃ z, atTime tr t = some (.inl (i,z)) := by
  rw [singles,mem_filter, and_iff_right (mem_univ _),singleAt]
  constructor
  · rintro ⟨s,z,rfl,e⟩
    exact ⟨z,by simpa [atTime,s.isLt] using e⟩
  · rintro ⟨z,e⟩
    unfold atTime at e
    split at e
    · exact ⟨_,z,rfl,e⟩
    · contradiction

theorem waiting_iff : i ∈ waiting tr (t+1) ↔
    ∃ p z, atTime tr t = some (.inr p) ∧ p z = i := by
  simp only [waiting,mem_filter,mem_univ,true_and,pending,Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨s,p,z,rfl,e,rfl⟩
    exact ⟨p,z,by simpa [atTime,s.isLt] using e,rfl⟩
  · rintro ⟨p,z,e,rfl⟩
    unfold atTime at e
    split at e
    · exact ⟨_,p,z,rfl,e,rfl⟩
    · contradiction

theorem uses_idle (h : atTime tr t = none) : newUses tr t = ∅ := by
  ext i
  simp [newUses,singles_iff,waiting_iff,h]

theorem uses_single {z : Bool} (h : atTime tr t = some (.inl (i,z))) :
    newUses tr t = {i} := by
  ext a
  simp [newUses,singles_iff,waiting_iff,h,eq_comm]

theorem uses_pair {p : Bool → Fin n} (h : atTime tr t = some (.inr p)) :
    newUses tr t = univ.image p ∧ waiting tr (t+1) = univ.image p := by
  have e : waiting tr (t+1) = univ.image p := by
    ext a
    simp [waiting_iff,h]; grind
  exact ⟨by ext a; simp [newUses,e,singles_iff,h],e⟩

theorem Legal.inactive (h : Legal k x y tr) (hi : i ∈ newUses tr t) :
    i ∉ busy k x y tr t := by
  rcases mem_union.mp hi with single|pair
  · obtain ⟨u,z,rfl,e⟩ := (mem_filter.mp single).2
    obtain ⟨off,no,_⟩ := h.single u i z e
    exact fun mem => (mem_union.mp mem).elim off (fun m => no (mem_filter.mp m).2)
  · obtain ⟨u,p,z,time,e,rfl⟩ := (mem_filter.mp pair).2
    rw [←Nat.succ.inj time]
    exact pair_not_busy h u p e z

theorem waiting_done (tr : Trace n j) : waiting tr (j+1) = ∅ := by
  ext i
  simp [waiting_iff,atTime]

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixSurvive
/-! Identify the survivor set by the fresh directions, and split the
next active set into survivors and the two sorts of possible joins. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n}

def survivors (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  (active k x y tr t).filter fun i => Event.turn (y i) t = Event.turn x t

def joins (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (t : ℕ) (S : Finset (Fin n)) :=
  S.filter fun i => central k x y i (t+1)

theorem keep_iff (h : central k x y i t) :
    central k x y i (t+1) ↔ Event.turn (y i) t = Event.turn x t := by
  unfold central at h ⊢
  rw [Path.follows,Path.follows,h]
  exact ⟨stepChoice,fun e => congrArg (Alias29.step _) e⟩

theorem survivor_iff : i ∈ survivors k x y tr t ↔
    i ∈ active k x y tr t ∧ central k x y i (t+1) := by
  rw [survivors,mem_filter]
  exact and_congr_right fun e => (keep_iff (mem_active.mp e).2).symm

theorem survivors_eq : survivors k x y tr t = active k x y tr t ↔ stays k x y tr t := by
  constructor
  · intro eq i mem
    exact (survivor_iff.mp (eq.symm ▸ mem)).2
  · intro h
    ext i
    rw [survivor_iff]
    exact ⟨And.left,fun e => ⟨e,h i e⟩⟩

theorem survivors_card : (survivors k x y tr t).card = (active k x y tr t).card ↔
    stays k x y tr t := by
  rw [←survivors_eq]
  exact ⟨fun e => eq_of_subset_of_card_le (filter_subset _ _) e.ge,fun e => congrArg card e⟩

theorem next_union (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :
    active k x y tr (t+1) =
      survivors k x y tr t ∪ joins k x y t (singles tr t) ∪ joins k x y t (waiting tr t) := by
  ext i
  rw [active_next,touched,busy,mem_union,mem_union,mem_union,mem_union,survivor_iff,
    joins,joins,mem_filter,mem_filter]
  tauto

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixPairJoin
/-! On a pending date only the inner helper can join. Its join and
the presence of service are exactly the two predicates on the mode. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
open PairPrice
variable {y : Fin n → Ticket} {tr : Trace n j} {p : Bool → Fin n} {u : Fin j}

theorem centered_lift {s v : Site} {d : ℤ} (small : d.natAbs ≤ 4) (site : shifted s v d) :
    v = s ↔ d = 0 := by
  unfold shifted Geometry.same at site
  rw [Fin.ext_iff]
  omega

def pendingMode (x : Ticket) (y : Fin n → Ticket) (p : Bool → Fin n) (t : ℕ) :=
  let a := Event.turn x t
  pairMode a (Event.turn x (t+1)) (Event.turn (y (p a)) (t+1))

theorem pending_info (h : Legal k x y tr) (e : tr u = some (.inr p)) :
    let a := Event.turn x u.val
    let t := u.val+1
    (central k x y (p a) (t+1) ↔ pendingMode x y p u.val = 2) ∧
    ¬central k x y (p (!a)) (t+1) ∧
    (free x tr t ↔ pendingMode x y p u.val = 0) := by
  let a := Event.turn x u.val
  let t := u.val+1
  have use := (h.double u p e).2
  have eq (z : Bool) : shifted ((Event.path k x).site (t+1))
      ((Event.path k (y (p z))).site (t+1))
      (PairPrice.delta a z (Event.turn (y (p z)) t) (Event.turn x t)) :=
    pendingChild _ _ _ _ (use z).1 (use z).2
  obtain ⟨small,_,large,bound⟩ := offsets a (Event.turn x t)
    (Event.turn (y (p a)) t) (Event.turn (y (p (!a))) t)
  refine ⟨(centered_lift (by omega) (eq a)).trans (pending_join _ _ _).symm,?_,?_⟩
  · intro hit
    have zero := (centered_lift bound (eq (!a))).mp hit
    rw [zero] at large
    omega
  · dsimp only [free,pendingMode]
    rw [pending_service,Nat.add_sub_cancel]
    exact ⟨And.right,fun hit => ⟨⟨_,u,p,a,rfl,e,rfl⟩,hit⟩⟩

theorem pending_joins (h : Legal k x y tr) (e : tr u = some (.inr p)) :
    joins k x y (u.val+1) (waiting tr (u.val+1)) =
      if pendingMode x y p u.val = 2 then {p (Event.turn x u.val)} else ∅ := by
  have now : atTime tr u.val = some (.inr p) := by simpa [atTime,u.isLt] using e
  rw [(uses_pair now).2]
  let a := Event.turn x u.val
  obtain ⟨inner,outer,_⟩ := pending_info h e
  ext i
  rw [joins,mem_filter,mem_image]
  split
  · rename_i mode
    rw [mem_singleton]
    constructor
    · rintro ⟨⟨z,_,rfl⟩,onSite⟩
      have casesZ : z = a ∨ z = !a := by cases z <;> cases a <;> decide
      rcases casesZ with rfl|rfl
      · rfl
      · exact (outer onSite).elim
    · rintro rfl
      exact ⟨⟨a,mem_univ _,rfl⟩,inner.mpr mode⟩
  · rename_i mode
    simp only [notMem_empty,iff_false]
    rintro ⟨⟨z,_,rfl⟩,onSite⟩
    have casesZ : z = a ∨ z = !a := by cases z <;> cases a <;> decide
    rcases casesZ with rfl|rfl
    · exact mode (inner.mp onSite)
    · exact outer onSite

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixPhysicalMode
/-! Interpret all pending modes at a natural date, including date zero
and dates without a pair. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j}

def paired (tr : Trace n j) (t : ℕ) : Bool :=
  match atTime tr t with
  | some (.inr _) => true
  | _ => false

def queued (tr : Trace n j) : ℕ → Bool
  | 0 => false
  | t+1 => paired tr t

def modeOf (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) : ℕ → ℕ
  | 0 => 0
  | t+1 =>
    match atTime tr t with
    | some (.inr p) => pendingMode x y p t
    | _ => 0

theorem mode_spec (h : Legal k x y tr) (t : ℕ) :
    (waiting tr t).card = 2*(queued tr t).toNat ∧
    (free x tr t ↔ queued tr t = true ∧ modeOf x y tr t = 0) ∧
    (joins k x y t (waiting tr t)).card = (decide (modeOf x y tr t = 2)).toNat ∧
    modeOf x y tr t < (if queued tr t then 3 else 1) := by
  have empty {u : ℕ} (none : waiting tr u = ∅) : ¬free x tr u := by
    rintro ⟨⟨i,hit⟩,_⟩
    have mem : i ∈ waiting tr u := mem_filter.mpr ⟨mem_univ _,hit⟩
    simp [none] at mem
  cases t with
  | zero =>
    simp [waiting_zero,empty (waiting_zero tr),joins,queued,modeOf]
  | succ t =>
    cases e : atTime tr t with
    | none =>
      have w : waiting tr (t+1) = ∅ := by ext i; simp [waiting_iff,e]
      simp [w,empty w,joins,queued,modeOf,paired,e]
    | some a =>
      cases a with
      | inl q =>
        have w : waiting tr (t+1) = ∅ := by ext i; simp [waiting_iff,e]
        simp [w,empty w,joins,queued,modeOf,paired,e]
      | inr p =>
        have w := (uses_pair e).2
        have lt : t < j := by by_contra no; simp [atTime,no] at e
        let u : Fin j := ⟨t,lt⟩
        have hit : tr u = some (.inr p) := by simpa [atTime,lt,u] using e
        have inj := pair_injective h u p hit
        have service : free x tr (t+1) ↔ pendingMode x y p t = 0 := (pending_info h hit).2.2
        have join := pending_joins h hit
        have bound : pendingMode x y p t < 3 := by
          unfold pendingMode pairMode
          dsimp only
          split <;> decide
        simp only [queued,modeOf,paired,e,Bool.toNat_true,if_true,true_and]
        refine ⟨?_,service,?_,bound⟩
        · rw [w,card_image_of_injective _ inj,card_univ]
          decide
        · change (joins k x y (u.val+1) _).card = (decide (pendingMode x y p u.val = 2)).toNat
          rw [join]
          split <;> rename_i e <;> simp [e]

theorem busy_size (h : Legal k x y tr) (t : ℕ) :
    (busy k x y tr t).card = (active k x y tr t).card + 2*(queued tr t).toNat := by
  rw [busy,card_union_of_disjoint (busy_disjoint h t),(mode_spec h t).1]

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixSplit
/-! The list fold over marks equals the powerset fold over their distinct
lane identities, including when several lanes carry the same mask. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset
variable {I M : Type} [DecidableEq I] [AddCommMonoid M]

def keepMark (x : ℕ) (m : Marks) : Marks := {m with active := x :: m.active}
def dropMark (x : ℕ) (m : Marks) : Marks := {m with retired := x :: m.retired}

def partitionMarks (mask : I → ℕ) (T : Finset I) : List I → Marks
  | [] => {}
  | i :: l =>
    if i ∈ T then keepMark (mask i) (partitionMarks mask T l)
    else dropMark (mask i) (partitionMarks mask T l)

theorem partition_insert (mask : I → ℕ) (T : Finset I) {i : I} {l : List I} (h : i ∉ l) :
    partitionMarks mask (insert i T) l = partitionMarks mask T l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [partitionMarks, mem_insert, Ne.symm h.1, false_or, ih h.2]

theorem split_cost (x : ℕ) (l : List Marks) (f : Marks → M) :
    ((l.flatMap fun m => [keepMark x m,dropMark x m]).map f).sum =
      (l.map fun m => f (dropMark x m) + f (keepMark x m)).sum := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,
      List.sum_cons,List.map_nil,List.sum_nil,add_zero]
    ac_rfl

theorem split_sum (mask : I → ℕ) (l : List I) (hl : l.Nodup) (f : Marks → M) :
    ((splitMarks (l.map mask)).map f).sum =
      ∑ T ∈ l.toFinset.powerset, f (partitionMarks mask T l) := by
  induction l generalizing f with
  | nil => simp only [splitMarks,List.map_nil,List.map_cons,List.sum_cons,List.sum_nil,add_zero,List.toFinset_nil,powerset_empty,sum_singleton,partitionMarks]
  | cons i l ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp hl
    have nm : i ∉ l.toFinset := by simpa using no
    rw [List.map_cons, splitMarks]
    change (((splitMarks (l.map mask)).flatMap fun m =>
      [keepMark (mask i) m,dropMark (mask i) m]).map f).sum = _
    rw [split_cost, ih nd, List.toFinset_cons, sum_powerset_insert nm, ←sum_add_distrib]
    apply sum_congr rfl
    intro T ht
    have off : i ∉ T := fun h => nm (mem_powerset.mp ht h)
    simp only [partitionMarks,if_neg off,mem_insert_self,if_true,partition_insert mask T no]

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixPermute
/-! Permuting a list of masks can always be realized by permuting the
underlying lane identities, even if several masks coincide. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset
variable {I : Type}

theorem lift_perm (mask : I → ℕ) {a b : List ℕ} (h : List.Perm a b)
    (l : List I) (eq : l.map mask = a) :
    ∃ l' : List I, List.Perm l l' ∧ l'.map mask = b := by
  induction h generalizing l with
  | nil => exact ⟨l,.refl _,eq⟩
  | cons x _ ih =>
    cases l with
    | nil => contradiction
    | cons i l =>
      obtain ⟨rfl,tailEq⟩ := List.cons.inj eq
      obtain ⟨r,p,h⟩ := ih l tailEq
      exact ⟨i :: r,p.cons i,by rw [List.map_cons,h]⟩
  | swap x y t =>
    cases l with
    | nil => contradiction
    | cons i l =>
      cases l with
      | nil => simp at eq
      | cons j l =>
        simp only [List.map_cons,List.cons.injEq] at eq
        exact ⟨j :: i :: l,.swap j i l,by simp only [List.map_cons,eq.1,eq.2.1,eq.2.2]⟩
  | trans _ _ ih jh =>
    obtain ⟨m,p,h⟩ := ih l eq
    obtain ⟨r,q,g⟩ := jh m h
    exact ⟨r,p.trans q,g⟩

theorem sort_lanes (mask : I → ℕ) (l : List I) :
    ∃ r : List I, List.Perm l r ∧ r.map mask = (l.map mask).mergeSort :=
  lift_perm mask (List.mergeSort_perm _ _).symm l rfl

theorem partition_lanes [DecidableEq I] (mask : I → ℕ) (T : Finset I) (l : List I) :
    partitionMarks mask T l =
    ⟨(l.filter (· ∈ T)).map mask,(l.filter (· ∉ T)).map mask⟩ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i ∈ T <;> simp [partitionMarks,ih,keepMark,dropMark,h]

theorem compact_lanes (mask : I → ℕ) (l : List I) (hl : l.Nodup) :
    ∃ f : Fin (l.map mask).length ↪ I,
      (∀ i, mask (f i) = (l.map mask).get i) ∧ (∀ i, i ∉ Set.range f → i ∉ l) := by
  let g : Fin (l.map mask).length → I := fun i => l.get ⟨i.val,by simpa using i.isLt⟩
  have inj : Function.Injective g := by
    intro i j e
    exact Fin.ext (congrArg (@Fin.val l.length) (hl.get_inj_iff.mp e))
  refine ⟨⟨g,inj⟩,?_,?_⟩
  · intro i
    simp [g]
  · intro i off mem
    obtain ⟨u,rfl⟩ := List.mem_iff_get.mp mem
    exact off ⟨⟨u.val,by simp⟩,rfl⟩

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixRegistry
/-! A lane label occurs at most once among active and retired masks.
The inactive list stays disjoint from the current active set. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset
variable {I : Type} {K S : Finset I} {μ : I → ℕ} {m : Marks}

structure Tracks (K : Finset I) (μ : I → ℕ) (m : Marks) (a r : List I) : Prop where
  left : m.active = a.map μ
  right : m.retired = r.map μ
  distinct : a.Nodup
  retired : r.Nodup
  inside : ∀ i ∈ a, i ∈ K
  outside : ∀ i ∈ r, i ∉ K
  absent : ∀ i, i ∉ a → i ∉ r → μ i = 0
  marked : ∀ i ∈ a ++ r, μ i ≠ 0

def Registry (K : Finset I) (μ : I → ℕ) (m : Marks) := ∃ a r, Tracks K μ m a r

theorem Registry.empty (K : Finset I) : Registry K (fun _ => 0) {} :=
  ⟨[],[],rfl,rfl,.nil,.nil,by simp,by simp,by simp,by simp⟩

variable {a r : List I}

theorem Tracks.nodup (h : Tracks K μ m a r) : (a ++ r).Nodup := by
  rw [List.nodup_append]
  exact ⟨h.distinct,h.retired,fun i hi j hr e => h.outside j hr (e ▸ h.inside i hi)⟩

theorem Tracks.sort (h : Tracks K μ m a r) : Registry K μ m.sort := by
  obtain ⟨x,p,e⟩ := sort_lanes μ a
  obtain ⟨y,q,g⟩ := sort_lanes μ r
  refine ⟨x,y,?_,?_,p.nodup_iff.mp h.distinct,q.nodup_iff.mp h.retired,?_,?_,?_,?_⟩
  · simp only [Marks.sort,h.left,e]
  · simp only [Marks.sort,h.right,g]
  · exact fun i hi => h.inside i (p.mem_iff.mpr hi)
  · exact fun i hi => h.outside i (q.mem_iff.mpr hi)
  · exact fun i no nr => h.absent i (fun m => no (p.mem_iff.mp m)) (fun m => nr (q.mem_iff.mp m))
  · intro i hi
    exact h.marked i ((p.append q).mem_iff.mpr hi)

variable [DecidableEq I]

def splitAt (μ : I → ℕ) (S : Finset I) (a : List I) (m : Marks) :=
  let d := partitionMarks μ (S ∩ a.toFinset) a
  {d with retired := d.retired ++ m.retired}

theorem Tracks.thin (h : Tracks K μ m a r) (sub : S ⊆ K) :
    Registry S μ (splitAt μ S a m) := by
  let T := S ∩ a.toFinset
  let yes := a.filter (· ∈ T)
  let no := a.filter (· ∉ T)
  have pos {i : I} (hi : i ∈ yes) : i ∈ S :=
    (mem_inter.mp (of_decide_eq_true (List.mem_filter.mp hi).2)).1
  have neg {i : I} (hi : i ∈ no) : i ∉ S := by
    obtain ⟨ma,e⟩ := List.mem_filter.mp hi
    exact fun ms => of_decide_eq_true e (mem_inter.mpr ⟨ms,List.mem_toFinset.mpr ma⟩)
  refine ⟨yes,no ++ r,?_,?_,h.distinct.filter _,?_,fun _ hi => pos hi,?_,?_,?_⟩
  · simp only [splitAt,partition_lanes,yes,T]
  · simp only [splitAt,partition_lanes,no,T,h.right,List.map_append]
  · rw [List.nodup_append]
    exact ⟨h.distinct.filter _,h.retired,fun i hi j hr e =>
      h.outside j hr (e ▸ h.inside i (List.mem_filter.mp hi).1)⟩
  · intro i hi
    rcases List.mem_append.mp hi with e|e
    · exact neg e
    · exact fun ms => h.outside i e (sub ms)
  · intro i hy hn
    have off := not_or.mp (mt List.mem_append.mpr hn)
    apply h.absent i _ off.2
    intro hi
    by_cases e : i ∈ T
    · exact hy (List.mem_filter.mpr ⟨hi,decide_eq_true e⟩)
    · exact off.1 (List.mem_filter.mpr ⟨hi,decide_eq_true e⟩)
  · intro i hi
    apply h.marked
    rcases List.mem_append.mp hi with e|e
    · exact List.mem_append.mpr (.inl (List.mem_filter.mp e).1)
    · rcases List.mem_append.mp e with f|f
      · exact List.mem_append.mpr (.inl (List.mem_filter.mp f).1)
      · exact List.mem_append.mpr (.inr f)

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixOld
/-! Group tests mark all current survivors. Existing anonymous lanes
are appended once and become named for the rest of the block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset
variable {I : Type} [DecidableEq I] {K : Finset I} {μ : I → ℕ} {m : Marks}

def groupMask (K : Finset I) (μ : I → ℕ) (u : ℕ) (i : I) :=
  if i ∈ K then μ i ||| 2^u else μ i

theorem Registry.old (h : Registry K μ m) (small : K.card ≤ 3) (u : ℕ) :
    Registry K (groupMask K μ u) (m.update K.card (2^u) .old) := by
  obtain ⟨a,r,h⟩ := h
  let l := (K \ a.toFinset).toList
  have mem (i : I) : i ∈ l ↔ i ∈ K ∧ i ∉ a := by simp [l]
  have all (i : I) : i ∈ a ++ l ↔ i ∈ K := by
    rw [List.mem_append,mem]
    by_cases e : i ∈ a
    · simp [e,h.inside i e]
    · simp [e]
  have len : l.length = K.card - a.length := by
    have sub : a.toFinset ⊆ K := fun i hi => h.inside i (List.mem_toFinset.mp hi)
    unfold l
    rw [Finset.length_toList,card_sdiff_of_subset sub,
      List.toFinset_card_of_nodup h.distinct]
  have added : l.map (groupMask K μ u) = List.replicate l.length (2^u) := by
    rw [List.eq_replicate_iff]
    refine ⟨List.length_map _,?_⟩
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    obtain ⟨inside,absent⟩ := (mem i).mp hi
    have zero := h.absent i absent (fun hr => h.outside i hr inside)
    simp [groupMask,inside,zero]
  have left : a.map (groupMask K μ u) = (a.map μ).map (· ||| 2^u) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    simp [groupMask,h.inside i hi]
  have right : r.map (groupMask K μ u) = r.map μ := by
    apply List.map_congr_left
    intro i hi
    simp [groupMask,h.outside i hi]
  refine ⟨a ++ l,r,?_,?_,?_,h.retired,fun i => (all i).mp,h.outside,?_,?_⟩
  · simp only [Marks.update,if_neg (not_lt.mpr small),h.left,List.length_map,
      List.map_append,left,added,len]
  · simp only [Marks.update,if_neg (not_lt.mpr small),h.right,right]
  · rw [List.nodup_append]
    exact ⟨h.distinct,Finset.nodup_toList _,fun i hi j hj e => ((mem j).mp hj).2 (e ▸ hi)⟩
  · intro i no nr
    have off := mt (all i).mpr no
    simp [groupMask,off,h.absent i (fun e => off (h.inside i e)) nr]
  · intro i hi
    by_cases e : i ∈ K
    · intro z
      have test := congrArg (fun v : ℕ => v.testBit u) z
      simp [groupMask,e] at test
    · rw [groupMask,if_neg e]
      exact h.marked i (List.mem_append.mpr (.inr ((List.mem_append.mp hi).resolve_left
        (mt (all i).mp e))))

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixRegister
/-! A new direct send uses one previously unmarked lane. A pending
lane joining without a send adds no mark. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset
variable {I : Type} [DecidableEq I] {K : Finset I} {μ : I → ℕ} {m : Marks}
variable {i : I} {b : ℕ}

theorem Registry.grow (h : Registry K μ m) (clear : μ i = 0) :
    Registry (insert i K) μ m := by
  obtain ⟨a,r,h⟩ := h
  refine ⟨a,r,h.left,h.right,h.distinct,h.retired,?_,?_,h.absent,h.marked⟩
  · exact fun j hj => mem_insert_of_mem (h.inside j hj)
  · intro j hj e
    rcases mem_insert.mp e with rfl|mem
    · exact h.marked j (List.mem_append.mpr (.inr hj)) clear
    · exact h.outside j hj mem

theorem Registry.send (h : Registry K μ m) (off : i ∉ K) (clear : μ i = 0)
    (nz : b ≠ 0) (k : ℕ) :
    Registry (insert i K) (Function.update μ i b) (m.update k b .join) ∧
    Registry K (Function.update μ i b) (m.update k b .leave) := by
  obtain ⟨a,r,h⟩ := h
  have absent : i ∉ a ++ r := fun e => h.marked _ e clear
  obtain ⟨na,nr⟩ := not_or.mp (mt List.mem_append.mpr absent)
  have mapped (l : List I) (no : i ∉ l) :
      l.map (Function.update μ i b) = l.map μ := by
    apply List.map_congr_left
    intro j hj
    have e : j ≠ i := fun eq => no (eq ▸ hj)
    rw [Function.update_of_ne e]
  have positive (j : I) (hj : j = i ∨ j ∈ a ++ r) :
      Function.update μ i b j ≠ 0 := by
    by_cases eq : j = i
    · simpa [eq] using nz
    rw [Function.update_of_ne eq]
    exact h.marked j (hj.resolve_left eq)
  constructor
  · refine ⟨i :: a,r,?_,?_,List.nodup_cons.mpr ⟨na,h.distinct⟩,h.retired,?_,?_,?_,?_⟩
    · simp only [Marks.update,h.left,List.map_cons,Function.update_self,mapped a na]
    · exact h.right.trans (mapped r nr).symm
    · intro j hj
      exact mem_insert.mpr ((List.mem_cons.mp hj).imp_right (h.inside j))
    · intro j hj e
      rcases mem_insert.mp e with eq|mem
      · exact nr (eq ▸ hj)
      · exact h.outside j hj mem
    · intro j hj hr
      obtain ⟨e,no⟩ := not_or.mp (mt List.mem_cons.mpr hj)
      rw [Function.update_of_ne e,h.absent j no hr]
    · exact fun j hj => positive j (List.mem_cons.mp hj)
  · refine ⟨a,i :: r,?_,?_,h.distinct,List.nodup_cons.mpr ⟨nr,h.retired⟩,h.inside,?_,?_,?_⟩
    · exact h.left.trans (mapped a na).symm
    · simp only [Marks.update,h.right,List.map_cons,Function.update_self,mapped r nr]
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|mem
      · exact off
      · exact h.outside j mem
    · intro j ha hj
      obtain ⟨e,no⟩ := not_or.mp (mt List.mem_cons.mpr hj)
      rw [Function.update_of_ne e,h.absent j ha no]
    · intro j hj
      apply positive
      simp only [List.mem_append,List.mem_cons] at hj ⊢
      tauto

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixTests
/-! The local cases for a trace. The pending inner lane can join on
any of the cases, after the rank decision has already been made. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset
variable {n : ℕ}

inductive RankAction (μ : Fin n → ℕ) (K : Finset (Fin n)) (k : ℕ) :
    Check → Finset (Fin n) → Finset (Fin n) → Prop where
  | skip : RankAction μ K k .skip ∅ K
  | old (size : k = K.card) :
      RankAction μ K k .old (if k > 3 then ∅ else K) K
  | join (i : Fin n) (clear : μ i = 0) (off : i ∉ K) :
      RankAction μ K k .join {i} (insert i K)
  | leave (i : Fin n) (clear : μ i = 0) (off : i ∉ K) :
      RankAction μ K k .leave {i} K
  | grow {d H L} (act : RankAction μ K k d H L)
      (i : Fin n) (clear : μ i = 0) (off : i ∉ H) : RankAction μ K k d H (insert i L)

variable {μ : Fin n → ℕ} {K H L : Finset (Fin n)} {k : ℕ} {d : Check} {m : Marks}

theorem RankAction.record (h : RankAction μ K k d H L) (t : ℕ) (r : Registry K μ m) :
    Registry L (groupMask H μ (t%4)) (m.update k (2^(t%4)) d) := by
  have zero : groupMask ∅ μ (t%4) = μ := by funext i; simp [groupMask]
  have one (i : Fin n) (clear : μ i = 0) :
      groupMask {i} μ (t%4) = Function.update μ i (2^(t%4)) := by
    funext j
    by_cases e : j = i
    · simp [e,groupMask,clear]
    · simp [e,groupMask]
  have nz : (2:ℕ)^(t%4) ≠ 0 := Nat.ne_of_gt (by positivity)
  induction h with
  | skip => rw [zero]; exact r
  | old size =>
    by_cases big : k > 3
    · rw [if_pos big,zero,Marks.update,if_pos big]; exact r
    · rw [if_neg big,size]
      exact r.old (by omega) (t%4)
  | join i clear off =>
    rw [one i clear]
    exact (r.send off clear nz k).1
  | leave i clear off =>
    rw [one i clear]
    exact (r.send off clear nz k).2
  | grow act i clear off ih => exact ih.grow (by simp [groupMask,off,clear])

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixAction
/-! Recover the test and the marked cohort from a physical action,
before adjoining any pending inner helper. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n} {μ : Fin n → ℕ}

def cohort (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ)
    (μ : Fin n → ℕ) (d : Check) :=
  RankAction μ (survivors k x y tr t) (active k x y tr t).card d
    ((calendar k x y tr).helpers t) (survivors k x y tr t ∪ joins k x y t (singles tr t))

theorem no_single (h : singles tr t = ∅) : (univ.filter (sends tr t)) = ∅ := by
  ext i
  have no : i ∉ singles tr t := by simp [h]
  exact iff_of_false (fun e => no (singles_iff.mpr ⟨false,(mem_filter.mp e).2⟩)) (notMem_empty _)

theorem cohort_skip (no : singles tr t = ∅) (skip : ¬groupTest k x y tr t) :
    cohort k x y tr t μ .skip := by
  unfold cohort
  simp only [calendar,if_neg skip,no_single no,no,joins,filter_empty,union_empty]
  exact .skip

theorem cohort_old (no : singles tr t = ∅) (stay : stays k x y tr t)
    (test : t = j ∨ (t < j ∧ atTime tr t = none ∧ ¬free x tr t)) :
    cohort k x y tr t μ .old := by
  have g : groupTest k x y tr t ↔ (active k x y tr t).card ≤ 3 :=
    ⟨And.left,fun e => ⟨e,test.imp_right fun h => ⟨h.1,h.2.1,h.2.2,stay⟩⟩⟩
  unfold cohort
  simp only [calendar,g,no_single no,no,joins,filter_empty,union_empty,survivors_eq.mpr stay]
  have act := RankAction.old (μ:=μ) (K:=active k x y tr t) rfl
  by_cases small : (active k x y tr t).card ≤ 3
  · simpa only [if_pos small,if_neg (not_lt.mpr small)] using act
  · simpa only [if_neg small,if_pos (lt_of_not_ge small)] using act

theorem cohort_direct (h : Legal k x y tr) (u : Fin j) (z : Bool) (e : tr u = some (.inl (i,z)))
    (clear : μ i = 0) :
    cohort k x y tr u.val μ (if z then .skip else
      if central k x y i (u.val+1) then .join else .leave) := by
  have now : atTime tr u.val = some (.inl (i,z)) := by simpa [atTime,u.isLt] using e
  have one : singles tr u.val = {i} := by
    ext a
    simp [singles_iff,now,eq_comm]
  have ng : ¬groupTest k x y tr u.val := by
    simp [groupTest,now,u.isLt.ne]
  obtain ⟨inactive,_,serve⟩ := h.single u i z e
  have off : i ∉ survivors k x y tr u.val := fun m => inactive (survivor_iff.mp m).1
  have join_one : joins k x y u.val {i} =
      if central k x y i (u.val+1) then {i} else ∅ := by
    ext a
    rw [joins,mem_filter,mem_singleton]
    split <;> simp only [mem_singleton,notMem_empty] <;> grind
  unfold cohort
  simp only [calendar,if_neg ng,one,join_one]
  cases z
  · have helper : univ.filter (sends tr u.val) = {i} := by
      ext a
      simp [sends,now,eq_comm]
    by_cases eq : central k x y i (u.val+1)
    · simpa [eq,helper] using
        (RankAction.join (K:=survivors k x y tr u.val) (k:=(active k x y tr u.val).card) i clear off)
    · simpa [eq,helper] using
        (RankAction.leave (K:=survivors k x y tr u.val) (k:=(active k x y tr u.val).card) i clear off)
  · have helper : univ.filter (sends tr u.val) = ∅ := by ext a; simp [sends,now]
    have ne : ¬central k x y i (u.val+1) := by
      intro eq
      have bad : (Event.path k x).site (u.val+1) = Sibling (Event.path k x) u.val :=
        eq.symm.trans serve
      rw [Path.follows] at bad
      exact stepDiff _ _ bad
    simp [helper,ne]
    exact .skip

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixDecision
/-! Read the recurrence's test choice from the physical trace. A final
test is compulsory even when there was pending service on that date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {μ : Fin n → ℕ}

def decision (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  match atTime tr t with
  | some (.inl (i,z)) =>
    if z then Check.skip else if central k x y i (t+1) then .join else .leave
  | some (.inr _) => .skip
  | none => if t = j ∨ (¬free x tr t ∧ stays k x y tr t) then .old else .skip

theorem Legal.decision (h : Legal k x y tr) (le : t ≤ j)
    (clear : ∀ i ∈ newUses tr t, μ i = 0) :
    cohort k x y tr t μ (Prefix.Exact.decision k x y tr t) := by
  unfold Prefix.Exact.decision
  cases e : atTime tr t with
  | none =>
    have empty : singles tr t = ∅ := by ext i; simp [singles_iff,e]
    simp only
    split
    · rename_i test
      rcases test with eq|⟨notFree,stay⟩
      · subst t
        exact cohort_old empty h.last (.inl rfl)
      · exact cohort_old empty stay (le.eq_or_lt.imp_right fun lt => ⟨lt,e,notFree⟩)
    · rename_i no
      apply cohort_skip empty
      exact fun g => no (g.2.imp_right fun a => a.2.2)
  | some a =>
    cases a with
    | inl q =>
      obtain ⟨i,z⟩ := q
      have zero := clear i (by rw [uses_single e]; simp)
      unfold atTime at e
      split at e
      · exact cohort_direct h _ z e zero
      · cases e
    | inr p =>
      have empty : singles tr t = ∅ := by ext i; simp [singles_iff,e]
      have lt : t < j := by
        by_contra bad
        simp [atTime,bad] at e
      exact cohort_skip empty (by simp [groupTest,lt.ne,e])

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixBackward
/-! The binomial initial distribution followed by rational continuation
values is bounded by the output of the integer forward fold. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
variable (price : Price) (r : Row) (a h m : ℕ)

def back : ℕ → State → ℚ
  | 0 => terminal r a h m
  | u+1 => step price r (r.last-u) (back u)

def future (t : ℕ) : State → ℚ := back price r a h m (r.last+1-t)

theorem back_nn (u : ℕ) : ∀ s, 0 ≤ back price r a h m u s := by
  induction u with
  | zero =>
    intro s
    rw [back]
    unfold terminal
    split <;> norm_num
  | succ u ih => exact step_nn _ _ _ _ ih

theorem future_step {t : ℕ} (le : t ≤ r.last) :
    future price r a h m t = step price r t (future price r a h m (t+1)) := by
  unfold future
  rw [show r.last+1-t = r.last-t+1 by omega, back,
      show r.last-(r.last-t)=t by omega, Nat.add_sub_add_right]

theorem future_bound :
    value (future price r a h m 0) (initial r) ≤ (numerator price r a h m : ℚ) := by
  apply forward _ _ _ _ _ (future price r a h m)
  · rw [future,Nat.sub_self,back]
  intro t le v _
  rw [future_step price r a h m le]
  exact step_bound price r t v.1 v.2 _ (back_nn _ _ _ _ _ _)

def root (r : Row) (f : State → ℚ) : ℚ :=
  ((List.range (r.lanes+1)).map fun k =>
    (r.lanes.choose k : ℚ) * ((r.width-1 : ℕ) : ℚ)^(r.lanes-k) / (r.width : ℚ)^r.lanes *
      f ⟨k,k,false,0,0,{}⟩).sum

theorem root_bound (pos : 0 < r.width) (f : State → ℚ) (nn : ∀ s, 0 ≤ f s) :
    root r f ≤ value f (initial r) / 2^256 := by
  unfold root initial value
  rw [List.map_map]
  induction List.range (r.lanes+1) with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,add_div]
    apply add_le_add _ ih
    dsimp only [Function.comp_apply]
    rw [mul_div_right_comm _ _ ((2:ℚ)^256)]
    exact mul_le_mul_of_nonneg_right (initial_bound _ _ _ pos) (nn _)

theorem backward (pos : 0 < r.width) :
    root r (future price r a h m 0) ≤ (numerator price r a h m : ℚ) / 2^256 :=
  (root_bound r pos _ (back_nn price r a h m _)).trans
    (div_le_div_of_nonneg_right (future_bound price r a h m) (by positivity))

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixOwner
/-! The initial binomial law by conditioning on the exact set of
owner matches. The target ticket can be fixed throughout. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Batch Finset PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

set_option maxRecDepth 16000
namespace Prefix.Exact

variable (k : Fin 3) (x : Ticket)

def matchSet (y : Fin n → Ticket) := univ.filter fun i => Event.owner k (y i) = Event.owner k x

def ownerLane (S : Finset (Fin n)) (i : Fin n) (y : Ticket) :=
  if i ∈ S then Event.owner k y = Event.owner k x else Event.owner k y ≠ Event.owner k x

theorem ownerExact (S : Finset (Fin n)) :
    (fun y => matchSet k x y = S) = history (ownerLane k x S) := by
  funext y
  apply propext
  simp only [matchSet,Finset.ext_iff,mem_filter,mem_univ,true_and,history,ownerLane]
  apply forall_congr'
  intro i
  by_cases hi : i ∈ S <;> simp [hi]

theorem ownerProb :
    probability (fun y => Event.owner k y = Event.owner k x) = 1 / (Event.width k : ℚ) := by
  unfold probability
  rw [ticketAxes k (fun u _ _ => Masks.ind (u = Event.owner k x))]
  simp only [avgConst]
  unfold avg
  rw [sum_eq_single_of_mem (Event.owner k x) (mem_univ _), Fintype.card_fin]
  · simp [Masks.ind]
  · intro i _ ne
    simp [Masks.ind,ne]

theorem matchProb (S : Finset (Fin n)) :
    probability (fun y => matchSet k x y = S) =
      ((Event.width k-1 : ℕ) : ℚ)^(n-S.card) / (Event.width k : ℚ)^n := by
  rw [ownerExact,historyProb,←prod_sdiff (subset_univ S)]
  have on : ∏ i ∈ S, probability (ownerLane k x S i) = (1 / (Event.width k : ℚ))^S.card := by
    rw [←prod_const]
    apply prod_congr rfl
    intro i hi
    have e : ownerLane k x S i = (fun y => Event.owner k y = Event.owner k x) := by
      funext y
      rw [ownerLane, if_pos hi]
    rw [e,ownerProb]
  have off : ∏ i ∈ univ \ S, probability (ownerLane k x S i) =
      (((Event.width k-1 : ℕ) : ℚ) / Event.width k)^(n-S.card) := by
    have size : (univ \ S).card = n-S.card := by simp [card_sdiff_of_subset]
    rw [←size,←prod_const]
    apply prod_congr rfl
    intro i hi
    have e : ownerLane k x S i = (fun y => Event.owner k y ≠ Event.owner k x) := by
      funext y
      rw [ownerLane, if_neg (mem_sdiff.mp hi).2]
    rw [e,offMean]
  have le : S.card ≤ n := by simpa using card_le_univ S
  rw [on, off, div_pow, div_pow, one_pow, div_mul_div_comm, mul_one,
      ←pow_add,Nat.sub_add_cancel le]

def startState (c : ℕ) : State := ⟨c,c,false,0,0,{}⟩

theorem root_eq (j : ℕ) (f : State → ℚ) :
    ∑ S ∈ (univ : Finset (Fin n)).powerset,
      probability (fun y => matchSet k x y = S) * f (startState S.card) =
    root ⟨Event.width k,n,j⟩ f := by
  simp_rw [matchProb]
  rw [countBySize _ (fun c => ((Event.width k-1 : ℕ) : ℚ)^(n-c) /
    (Event.width k : ℚ)^n * f (startState c)), card_univ,Fintype.card_fin]
  unfold root
  dsimp only
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  apply sum_congr rfl
  intro c _
  rw [nsmul_eq_mul]
  unfold startState
  ring

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixAccrue
/-! Pay for a rank block exactly once, on its last observed date.
Blocks beyond the horizon have probability at most one. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset Contacts RankMask
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def completed (j t : ℕ) : Finset (Fin 11) :=
  univ.filter fun b => 4*b.val ≤ j ∧ min (4*b.val+3) j < t

theorem completed_next {j t : ℕ} (le : t ≤ j) (b : Fin 11) (eq : b.val = t/4) :
    b ∉ completed j t ∧ completed j (t+1) =
      if t%4 = 3 ∨ t = j then insert b (completed j t) else completed j t := by
  constructor
  · simp only [completed,mem_filter,mem_univ,true_and]
    omega
  · ext i
    split <;> simp only [mem_insert,Fin.ext_iff,completed,mem_filter,mem_univ,true_and] <;> omega

variable {I : Type} [Fintype I] [DecidableEq I] (q : Tests I)

def piece (b : Fin 11) := price (digitTest b.val) (q.eligible b) (q.required b) (q.forbidden b)

theorem piece_bounds (b : Fin 11) : 0 ≤ piece q b ∧ piece q b ≤ 1 := by
  let _ : Nonempty (Fin (Paths.radix b.val)) := ⟨⟨0,(Paths.limits b.val).1⟩⟩
  rw [piece,price_eq]
  constructor
  · unfold avg
    exact div_nonneg (sum_nonneg fun z _ => probNN _) (Nat.cast_nonneg _)
  · refine le_trans ?_ (le_of_eq (avgConst (A:=Fin (Paths.radix b.val)) 1))
    apply avgMono
    intro z
    unfold probability
    refine le_trans ?_ (le_of_eq (avgConst (A:=I → Fin (Paths.radix b.val)) 1))
    apply avgMono
    intro y
    unfold Masks.ind
    split <;> norm_num

def accrued (j t : ℕ) := ∏ b ∈ completed j t, piece q b

omit [DecidableEq I] in
theorem accrued_zero (j : ℕ) : accrued q j 0 = 1 := by simp [accrued,completed]

theorem accrued_nn (j t : ℕ) : 0 ≤ accrued q j t :=
  prod_nonneg fun b _ => (piece_bounds q b).1

theorem accrued_final (j : ℕ) : q.cost ≤ accrued q j (j+1) := by
  let s := completed j (j+1)
  change (∏ b, piece q b) ≤ ∏ b ∈ s, piece q b
  rw [←prod_sdiff (subset_univ s)]
  exact mul_le_of_le_one_left (accrued_nn q _ _)
    (prod_le_one (fun b _ => (piece_bounds q b).1) (fun b _ => (piece_bounds q b).2))

theorem accrued_next (r : Row) {t : ℕ} (le : t ≤ r.last) (b : Fin 11) (eq : b.val = t/4)
    (fee : ℚ) (pay : closing r t = true → piece q b ≤ fee)
    (skip : closing r t = false → fee = 1) :
    accrued q r.last (t+1) ≤ accrued q r.last t * fee := by
  obtain ⟨out,next⟩ := completed_next le b eq
  unfold accrued
  rw [next]
  split
  · rename_i h
    rw [prod_insert out,mul_comm]
    exact mul_le_mul_of_nonneg_left (pay (by simpa [closing] using h)) (accrued_nn q _ _)
  · rename_i h
    rw [skip (by simp [closing]; tauto),mul_one]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixQuote
/-! Integer rank price for the forward fold, with the target fixed for
all four dates. Repeated masks use one factor per eligible lane. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open _root_.Alias29.Alphabet

def wordCount (b : Nat) := if b < 2 then 255 else if b < 8 then 1445 else 2025

def alphabet (b : Nat) :=
  if b = 0 then top else if b = 1 then second else if b < 8 then middle else last

def choices (b : Nat) := (List.range (wordCount b)).map (word (alphabet b))

def below (b z mask : Nat) :=
  if mask = 0 then wordCount b else
  ((choices b).filter fun y => (List.range 4).all fun t =>
    !mask.testBit t || digit y t < digit z t).length

/-- Inclusion-exclusion over required dates. The low four bits of a mask
encode the dates within a single block. -/
def rankCount (b fail : Nat) (masks : List Nat) : Int :=
  let required := masks.foldl (· ||| ·) 0
  let subsets := (List.range 16).filter fun d =>
    (d &&& required) == d && (d &&& fail) == 0
  let cost (d : Nat) : Nat :=
    ((choices b).map fun z =>
      (masks.map fun m => below b z (m &&& (d ||| fail))).prod).sum
  (subsets.map fun d =>
    let size := ((List.range 4).filter (fun i => d.testBit i)).length
    (-1 : Int)^size * cost d).sum

def rankPrice (t : Nat) (last : Bool) (masks : List Nat) : Nat :=
  if masks.isEmpty then unit else
  let b := t/4
  let fail := if last then 2^(t%4) else 0
  ceilDiv ((rankCount b fail masks).toNat * unit) (wordCount b ^ (masks.length+1))

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixCount
/-! The executable mask score counts assignments to the marked lanes.
The alphabet is a list with multiplicity. All sums over words are sums
over indices, even when distinct indices encode the same four digits. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset _root_.Alias29.Alphabet
open scoped Classical
set_option maxHeartbeats 1800000

abbrev Index (b : ℕ) := Fin (wordCount b)

def entry (b : ℕ) (i : Index b) := word (alphabet b) i.val

def wins (b : ℕ) (z y : Index b) (t : Fin 4) :=
  digit (entry b z) t.val ≤ digit (entry b y) t.val

def marksOf (l : List ℕ) (i : Fin l.length) := dates (l.get i)

theorem sum_choices (b : ℕ) (f : ℕ → ℕ) :
    ((choices b).map f).sum = ∑ z : Index b, f (entry b z) := by
  rw [choices, List.map_map, ←List.sum_toFinset _ List.nodup_range]
  symm
  apply sum_bij (fun z _ => z.val)
  · exact fun z _ => List.mem_toFinset.mpr (List.mem_range.mpr z.isLt)
  · exact fun _ _ _ _ h => Fin.ext h
  · intro i hi
    exact ⟨⟨i,List.mem_range.mp (List.mem_toFinset.mp hi)⟩,mem_univ _,rfl⟩
  · exact fun _ _ => rfl

theorem count_choices (b : ℕ) (p : ℕ → Bool) :
    ((choices b).filter p).length =
    (univ.filter (fun i : Index b => p (entry b i))).card := by
  have h (l : List ℕ) : (l.filter p).length = (l.map fun v => if p v then 1 else 0).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => cases e : p a <;> simp [e,ih,Nat.add_comm]
  rw [h, sum_choices, sum_boole, Nat.cast_id]

theorem below_eq (b : ℕ) (z : Index b) (m : ℕ) :
    below b (entry b z) m = (RankMask.below (wins b) z (dates m)).card := by
  unfold below RankMask.below
  split
  · rename_i e
    simp [e,dates_zero,Index]
  rw [count_choices]
  apply congrArg Finset.card
  ext y
  simp only [mem_filter, mem_univ, true_and, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, mem_dates, wins, not_le]
  constructor
  · intro h i hi
    exact (h i.val i.isLt).resolve_left (by simp [hi])
  · intro h i hi
    cases e : m.testBit i with
    | false => exact .inl rfl
    | true => exact .inr (h ⟨i,hi⟩ e)

theorem rankCount_eq (b fail : ℕ) (l : List ℕ) :
    rankCount b fail l =
      ∑ z : Index b, RankMask.score (wins b) (marksOf l)
        (dates (l.foldl (· ||| ·) 0) \ dates fail) (dates fail) z := by
  unfold RankMask.score
  rw [sum_comm]
  simp_rw [←mul_sum]
  rw [←sum_subsets]
  unfold rankCount
  dsimp only
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  rw [count_bits, sum_choices, Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro z _
  rw [←Fin.prod_univ_fun_getElem, Nat.cast_prod]
  apply prod_congr rfl
  intro i _
  rw [below_eq, dates_and, dates_or]
  rfl

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixRankBound
/-! The fold may remove unmarked lanes before computing a block price.
Rank probabilities are then bounded by the integer price divided by 2^48. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset Contacts RankMask
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

theorem wins_eq (b : ℕ) : wins b = digitTest b := by
  funext z y t
  unfold wins digitTest Paths.digitAt
  rw [Nat.mod_eq_of_lt t.isLt]
  rfl

theorem restrict_price {I J W T : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype W] [Nonempty W] [DecidableEq T]
    (test : W → W → T → Prop) (mask : I → Finset T) (sub : J → Finset T)
    (R E : Finset T) (f : J ↪ I) (copy : ∀ i, mask (f i) = sub i)
    (rest : ∀ i, i ∉ Set.range f → mask i = ∅) :
    price test mask R E = price test sub R E := by
  rw [price_eq, price_eq]
  apply congrArg avg
  funext z
  rw [RankMask.factors, RankMask.factors]
  apply sum_congr rfl
  intro D _
  congr 1
  let v := fun i => ((RankMask.below test z (mask i ∩ (D ∪ E))).card : ℚ) / Fintype.card W
  have eq : ∏ i, v i = ∏ i ∈ univ.map f, v i := by
    symm
    apply prod_subset (subset_univ _)
    intro i _ h
    have e := rest i (by simpa [Set.mem_range] using h)
    have nz : (Fintype.card W : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [v,e,RankMask.below,nz]
  rw [prod_map] at eq
  simpa only [v,copy] using eq

def passSet (l : List ℕ) (fail : ℕ) := dates (l.foldl (· ||| ·) 0) \ dates fail

theorem compact_price (t : ℕ) (last : Bool) (l : List ℕ) :
    let f := if last then 2^(t%4) else 0
    price (digitTest (t/4)) (marksOf l) (passSet l f) (dates f) ≤
      (rankPrice t last l : ℚ) / unit := by
  dsimp only
  let b := t/4
  let f := if last then 2^(t%4) else 0
  have pos : 0 < wordCount b := by unfold wordCount; split_ifs <;> decide
  have posU : 0 < unit := by decide
  rw [←wins_eq]
  change price (wins b) (marksOf l) (passSet l f) (dates f) ≤ _
  unfold rankPrice
  split
  · have nz : (unit : ℚ) ≠ 0 := by exact_mod_cast posU.ne'
    let _ : Nonempty (Index b) := ⟨⟨0,pos⟩⟩
    rw [div_self nz, price_eq]
    refine le_trans ?_ (le_of_eq (avgConst (A:=Index b) 1))
    apply avgMono
    intro z
    unfold probability
    refine le_trans ?_ (le_of_eq (avgConst (A:=Fin l.length → Index b) 1))
    apply avgMono
    intro y
    unfold Masks.ind
    split <;> norm_num
  · unfold price passSet
    rw [←rankCount_eq, Fintype.card_fin, Fintype.card_fin,
      ←pow_succ, ←Nat.cast_pow]
    refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      (fixed_bound (rankCount b f l).toNat unit (d:=(wordCount b)^(l.length+1))
        (by positivity) posU)
    have le : rankCount b f l ≤ ((rankCount b f l).toNat : ℤ) := by omega
    exact_mod_cast le

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixCompile
/-! If eligible lanes are represented by a compact list, the date
constraints can be read from the union of its masks. A forbidden date
with no eligible lanes always fails, hence needs no test. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset Contacts RankMask
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem union_dates (l : List ℕ) (z : ℕ) (s : Fin 4) :
    s ∈ dates (l.foldl (· ||| ·) z) ↔ s ∈ dates z ∨ ∃ m ∈ l, s ∈ dates m := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons,ih,dates_or,mem_union]
    simp only [List.mem_cons]
    grind

theorem marked_dates (l : List ℕ) (s : Fin 4) :
    s ∈ dates (l.foldl (· ||| ·) 0) ↔ ∃ i, s ∈ marksOf l i := by
  rw [union_dates,dates_zero]
  simp only [notMem_empty,false_or,marksOf]
  constructor
  · rintro ⟨m,hm,h⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
    exact ⟨i,h⟩
  · rintro ⟨i,h⟩
    exact ⟨_,List.get_mem _ _,h⟩

theorem compact_test (t : ℕ) (last : Bool) (l : List ℕ) (R E : Finset (Fin 4))
    (req : ∀ s, (∃ i, s ∈ marksOf l i) →
      s ∉ dates (if last then 2^(t%4) else 0) → s ∈ R)
    (ban : ∀ s, (∃ i, s ∈ marksOf l i) →
      s ∈ dates (if last then 2^(t%4) else 0) → s ∈ E) :
    price (digitTest (t/4)) (marksOf l) R E ≤ (rankPrice t last l : ℚ) / unit := by
  refine le_trans ?_ (compact_price t last l)
  rw [price_eq,price_eq]
  apply avgMono
  intro z
  unfold probability
  apply avgMono
  intro y
  unfold Masks.ind
  split
  · rename_i ok
    apply le_of_eq
    symm
    apply if_pos
    constructor
    · intro s h
      obtain ⟨mem,off⟩ := mem_sdiff.mp h
      exact ok.1 s (req s ((marked_dates l s).mp mem) off)
    · intro s h hit
      obtain ⟨i,mem,test⟩ := hit
      exact ok.2 s (ban s ⟨i,mem⟩ h) ⟨i,mem,test⟩
  · split_ifs <;> norm_num

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixBlockPrice
/-! Charge the rank tests of a completed block against the price of its
compact list of nonempty masks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset RankMask
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {u t : ℕ}

theorem helper_time {i : Fin n} (h : i ∈ (calendar k x y tr).helpers u) :
    u ≤ j ∧ (u < j → (calendar k x y tr).need u) ∧
    (u = j → (calendar k x y tr).miss u) := by
  simp only [calendar] at h ⊢
  split at h
  · rename_i g
    refine ⟨?_,fun lt => ⟨lt,.inl g⟩,fun e => ⟨e,g⟩⟩
    rcases g.2 with eq|⟨lt,_⟩ <;> omega
  · have hit := (mem_filter.mp h).2
    have lt : u < j := by
      by_contra no
      simp [sends,atTime,no] at hit
    exact ⟨lt.le,fun _ => ⟨lt,.inr ⟨i,hit⟩⟩,fun e => (lt.ne e).elim⟩

theorem last_date (b : Fin 11) (s : Fin 4) (eq : b.val = t/4)
    (le : t ≤ j) (close : closing ⟨Event.width k,n,j⟩ t = true) :
    s ∈ dates (if t == j then 2^(t%4) else 0) ↔ date b s = j := by
  simp only [closing,Bool.or_eq_true,beq_iff_eq] at close
  unfold date
  split
  · rename_i e
    simp only [beq_iff_eq] at e
    simp [Nat.testBit_two_pow]
    omega
  · rename_i e
    simp only [beq_iff_eq] at e
    rw [dates_zero]
    simp only [notMem_empty,false_iff]
    omega

theorem block_price (b : Fin 11) (eq : b.val = t/4)
    (le : t ≤ j) (close : closing ⟨Event.width k,n,j⟩ t = true)
    (l : List ℕ) (f : Fin l.length ↪ Fin n)
    (copy : ∀ i, (calendar k x y tr).tests.eligible b (f i) = marksOf l i)
    (rest : ∀ i, i ∉ Set.range f → (calendar k x y tr).tests.eligible b i = ∅) :
    let q := (calendar k x y tr).tests
    price (digitTest b.val) (q.eligible b) (q.required b) (q.forbidden b) ≤
      (rankPrice t (t == j) l : ℚ) / unit := by
  dsimp only
  let _ : Nonempty (Fin (Paths.radix b.val)) := ⟨⟨0,(Paths.limits b.val).1⟩⟩
  rw [restrict_price _ _ _ _ _ f copy rest,eq]
  apply compact_test
  · rintro s ⟨i,h⟩ off
    rw [←copy] at h
    have info := helper_time (mem_filter.mp h).2
    have ne := mt (last_date (k:=k) b s eq le close).mpr off
    exact mem_filter.mpr ⟨mem_univ _,info.2.1 (lt_of_le_of_ne info.1 ne)⟩
  · rintro s ⟨i,h⟩ onDate
    rw [←copy] at h
    have info := helper_time (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,info.2.2 ((last_date (k:=k) b s eq le close).mp onDate)⟩

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixBlockStep
/-! Maintain the accumulated rank factor from one frame to the next.
The lane witness is needed only when a block closes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset RankMask
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact

def Compiled (q : Tests (Fin n)) (b : Fin 11) (m : Marks) :=
  ∃ (l : List (Fin n)) (μ : Fin n → ℕ), l.Nodup ∧
    m.active ++ m.retired = l.map μ ∧
    (∀ i, q.eligible b i = dates (μ i)) ∧
    (∀ i, i ∉ l → μ i = 0)

theorem rank_step (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j)
    (hj : j < 44) (t : ℕ) (le : t ≤ j) (s : State) (m : Marks) (v : Move)
    (compiled : closing ⟨Event.width k,n,j⟩ t = true → ∀ b : Fin 11, b.val = t/4 →
      Compiled (calendar k x y tr).tests b (updated t s m v)) :
    accrued (calendar k x y tr).tests j (t+1) ≤ accrued (calendar k x y tr).tests j t *
      multiplier rankPrice ⟨Event.width k,n,j⟩ t s m v := by
  let r : Row := ⟨Event.width k,n,j⟩
  let b : Fin 11 := ⟨t/4,by omega⟩
  refine accrued_next _ r le b rfl _ ?_ ?_
  · intro close
    obtain ⟨l,μ,nd,eq,datesEq,rest⟩ := compiled close b rfl
    obtain ⟨f,copy,off⟩ := compact_lanes μ l nd
    unfold multiplier
    dsimp only
    rw [if_pos close,eq]
    refine block_price (k:=k) (x:=x) (y:=y) (tr:=tr) b rfl le close _ f ?_ ?_
    · intro i
      rw [datesEq,copy]
      rfl
    · intro i h
      rw [datesEq,rest i (off i h),dates_zero]
  · intro no
    unfold multiplier
    dsimp only
    rw [if_neg (by simpa only [no] using Bool.false_ne_true : ¬closing r t = true)]

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixMaskTime
/-! A running mask contains exactly those tests already made in this
four-date block. It is cleared when the block closes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset RankMask
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {c : Calendar (Fin n)} {μ : Fin n → ℕ} {b : Fin 11} {t : ℕ} {m : Marks}

def Current (c : Calendar (Fin n)) (b : Fin 11) (t : ℕ) (μ : Fin n → ℕ) :=
  ∀ i s, s ∈ dates (μ i) ↔ date b s < t ∧ i ∈ c.helpers (date b s)

theorem current_start (c : Calendar (Fin n)) (b : Fin 11) :
    Current c b (4*b.val) (fun _ => 0) := by
  intro i s
  rw [dates_zero]
  simp [date]

def addDate (μ : Fin n → ℕ) (t : ℕ) (S : Finset (Fin n)) (i : Fin n) :=
  if i ∈ S then μ i ||| 2^(t%4) else μ i

theorem Current.next (h : Current c b t μ) (eq : b.val = t/4) :
    Current c b (t+1) (addDate μ t (c.helpers t)) := by
  intro i s
  have same : t%4 = s.val ↔ date b s = t := by unfold date; omega
  by_cases hit : i ∈ c.helpers t
  · rw [addDate,if_pos hit,dates_or,mem_union,h,mem_dates,Nat.testBit_two_pow]
    by_cases e : date b s = t
    · simp [e,hit,(same.mpr e)]
    · have diff : t%4 ≠ s.val := mt same.mp e
      simp [diff,show date b s < t+1 ↔ date b s < t by omega]
  · rw [addDate,if_neg hit,h]
    by_cases e : date b s = t
    · simp [e,hit]
    · rw [show date b s < t+1 ↔ date b s < t by omega]

theorem Current.compile {K : Finset (Fin n)} (h : Current c b (t+1) μ)
    (r : Registry K μ m) (after : ∀ i s, i ∈ c.helpers (date b s) → date b s ≤ t) :
    Compiled c.tests b m := by
  obtain ⟨a,d,r⟩ := r
  refine ⟨a ++ d,μ,r.nodup,by rw [r.left,r.right,List.map_append],?_,?_⟩
  · intro i
    ext s
    rw [h]
    simp only [Calendar.tests,mem_filter,mem_univ,true_and]
    exact ⟨fun e => ⟨Nat.lt_succ_of_le (after i s e),e⟩,And.right⟩
  · intro i no
    exact r.absent i (fun e => no (List.mem_append.mpr (.inl e)))
      (fun e => no (List.mem_append.mpr (.inr e)))

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixRankAdvance
/-! Propagate both the label masks and the paid rank product through
one physical action. The result is uniform in the future trace. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset RankMask
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {μ : Fin n → ℕ}
variable {K L H : Finset (Fin n)} {t : ℕ} {m : Marks}

def Matches (j t : ℕ) (μ : Fin n → ℕ) (c : Calendar (Fin n)) :=
  t ≤ j → ∀ b : Fin 11, b.val = t/4 → Current c b t μ

def advanceMask (r : Row) (t : ℕ) (H : Finset (Fin n)) (μ : Fin n → ℕ) :=
  if closing r t then (fun _ => 0) else groupMask H μ (t%4)

theorem rank_advance (hj : j < 44) (le : t ≤ j) (s : State) (v : Move)
    (track : Registry K μ m)
    (act : RankAction μ K s.center v.check H L)
    (actual : (calendar k x y tr).helpers t = H)
    (matchAt : Matches j t μ (calendar k x y tr)) :
    let r : Row := ⟨Event.width k,n,j⟩
    let c := calendar k x y tr
    let ν := advanceMask r t H μ
    Registry L ν (target r t s m v).marks ∧ Matches j (t+1) ν c ∧
      accrued c.tests j (t+1) ≤ accrued c.tests j t * multiplier rankPrice r t s m v := by
  let r : Row := ⟨Event.width k,n,j⟩
  have updatedReg : Registry L (groupMask H μ (t%4)) (updated t s m v) :=
    act.record t track
  have current (b : Fin 11) (eq : b.val = t/4) :
      Current (calendar k x y tr) b (t+1) (groupMask H μ (t%4)) := by
    rw [←actual]
    exact (matchAt le b eq).next eq
  refine ⟨?_,?_,rank_step k x y tr hj t le s m v ?_⟩
  · simp only [target,advanceMask]
    split
    · exact Registry.empty _
    · obtain ⟨_,_,proof⟩ := updatedReg
      exact proof.sort
  · intro ht b eq
    unfold advanceMask
    split
    · rename_i h
      simp only [closing,Bool.or_eq_true,beq_iff_eq] at h
      have e : t+1 = 4*b.val := by omega
      rw [e]
      exact current_start _ _
    · rename_i h
      simp only [closing,Bool.or_eq_true,beq_iff_eq] at h
      exact current b (by omega)
  · intro close b eq
    apply (current b eq).compile updatedReg
    intro i z hz
    have bound := (helper_time hz).1
    simp only [closing,Bool.or_eq_true,beq_iff_eq] at close
    unfold date at *
    omega

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixPoints
/-! Both the initial and the reactivation bounds fit the integer point
rates used in the transition fold. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Prefix.Exact

def rate (k : Fin 3) (t : ℕ) (g : GoalSite) (virgin : Bool) : ℚ :=
  (point (Event.width k) t g.distance virgin : ℚ) / unit

theorem first_le_rate (k : Fin 3) (t : ℕ) (g : GoalSite) (virgin : Bool) :
    firstRate k t g ≤ rate k t g virgin := by
  have pos : 0 < Event.width k - 1 := by fin_cases k <;> decide
  have scale : 0 < unit := by decide
  unfold rate point firstRate
  dsimp only
  refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _))
    (Nat.cast_nonneg _))
  split
  · exact_mod_cast fixed_bound _ unit (d:=(Event.width k-1)*2^t) (by positivity) scale
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem released_le_rate (k : Fin 3) {t : ℕ} (ht : 9 ≤ t) (g : GoalSite) :
    (g.mult : ℚ) / 2048 ≤ rate k t g false := by
  unfold rate point
  dsimp only
  refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _))
    (Nat.cast_nonneg _))
  have h : ¬ t < 9 := by omega
  simp only [h, decide_false, Bool.or_self, Bool.false_eq_true, if_false]
  cases g <;> decide +kernel

theorem firstActivation (k : Fin 3) (x : Ticket) {t : ℕ} (hi : t ≤ 44) (g : GoalSite)
    (s : Site) (far : distanceAtLeast ((Event.path k x).site t) s g.distance) (virgin : Bool) :
    probability (fun y => (Event.path k y).site t = s ∧ Event.owner k y ≠ Event.owner k x) ≤
      probability (fun y => Event.owner k y ≠ Event.owner k x) * rate k t g virgin :=
  (firstPoint k x hi g s far).trans
    (mul_le_mul_of_nonneg_left (first_le_rate k t g virgin) (probNN _))

theorem reactivation (k : Fin 3) {r t : ℕ} (lo : 1 ≤ r) (time : r ≤ t) (hi : t ≤ 44)
    (w : Path) {d : ℤ} (nz : d ≠ 0) (small : d.natAbs ≤ 4) (g : GoalSite)
    (s : Site) (far : distanceAtLeast (w.site t) s g.distance)
    (H : Ticket → Prop) (stable : stableUntil k r t H)
    (start : ∀ y, H y → shifted (w.site r) ((Event.path k y).site r) d) :
    probability (fun y => H y ∧ (Event.path k y).site t = s) ≤
      probability H * (priorFee d * rate k t g false) := by
  by_cases h : 9 ≤ t
  · refine (returnPoint k time hi w nz small g s far H stable start).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (released_le_rate k h g) (Nat.cast_nonneg _)) (probNN _)
  have zero : probability (fun y => H y ∧ (Event.path k y).site t = s) = 0 := by
    unfold probability avg
    rw [sum_eq_zero, zero_div]
    intro y _
    apply if_neg
    rintro ⟨hy, rfl⟩
    have gap := (returnFee nz small g (reaches time nz (start y hy) far)).1
    omega
  rw [zero]
  exact mul_nonneg (probNN _) (mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixPin
/-! Pinning an inactive lane to a service site leaves the current turn
unseen. The return price is charged against the previous release fee.
A positive point event must also satisfy the minimum return age. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Prefix.Exact
variable {r t : ℕ} {H : Ticket → Prop}

def pin (k : Fin 3) (t : ℕ) (H : Ticket → Prop) (s : Site) (y : Ticket) :=
  H y ∧ (Event.path k y).site t = s

theorem pin_ready (free : Exposed k r H) (time : r ≤ t) (hi : t ≤ 46) (s : Site) :
    Exposed k t (pin k t H s) :=
  (free.later time).both (exposedSite k hi s)

theorem pin_turn (free : Exposed k r H) (time : r ≤ t) (hi : t < 46) (s : Site) (c : Bool) :
    probability (fun y => pin k t H s y ∧ Event.turn y t = c) =
      probability (pin k t H s) * (1/2) :=
  turnExact (pin_ready free time hi.le s) hi c

structure Release (k : Fin 3) (w : Path) (r : ℕ) (H : Ticket → Prop) (d : ℤ) : Prop where
  pos : 0 < r
  nz : d ≠ 0
  small : d.natAbs ≤ 4
  ready : Exposed k r H
  site : ∀ y, H y → shifted (w.site r) ((Event.path k y).site r) d

variable {w : Path} {d : ℤ} {s : Site} {g : GoalSite}

theorem Release.age (h : Release k w r H d) (time : r ≤ t)
    (far : distanceAtLeast (w.site t) s g.distance) {y : Ticket} (hy : pin k t H s y) :
    r + 8 ≤ t ∧ (g = .center → r + 9 ≤ t) ∧
    2^(11-(t-r)) ≤ priorFee d * g.mult := by
  obtain ⟨ok,rfl⟩ := hy
  obtain ⟨gap,center,cost⟩ := returnFee h.nz h.small g (reaches time h.nz (h.site y ok) far)
  exact ⟨by omega,fun e => by have := center e; omega,cost⟩

theorem Release.price (h : Release k w r H d) (time : r ≤ t) (hi : t ≤ 46)
    (far : distanceAtLeast (w.site t) s g.distance) :
    probability (pin k t H s) ≤ probability H * (priorFee d * rate k t g false) := by
  by_cases ex : ∃ y, pin k t H s y
  · obtain ⟨y,hy⟩ := ex
    obtain ⟨lo,_,cost⟩ := h.age time far hy
    refine (pointAfter h.ready time hi s).trans (mul_le_mul_of_nonneg_left ?_ (probNN _))
    have pos := h.pos
    have age : 9 ≤ t := by omega
    have step : (1:ℚ) / 2^min 11 (t-r) = (2:ℚ)^(11-(t-r))/2048 := by
      rw [div_eq_div_iff (by positivity) (by norm_num),one_mul,←pow_add,
        show 11-(t-r) + min 11 (t-r) = 11 by omega]
      norm_num
    rw [step]
    refine le_trans (div_le_div_of_nonneg_right ?_ (by norm_num : (0:ℚ) ≤ 2048))
      (show (priorFee d : ℚ) * g.mult / 2048 ≤ _ from ?_)
    · exact_mod_cast cost
    · rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (released_le_rate k age g) (Nat.cast_nonneg _)
  · have zero : probability (pin k t H s) = 0 := by
      unfold probability avg
      rw [sum_eq_zero,zero_div]
      exact fun y _ => if_neg (fun e => ex ⟨y,e⟩)
    rw [zero]
    exact mul_nonneg (probNN _) (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixDormant
/-! Pay a new point probability from a dormant lane's stored fee.
A discounted release cannot return before the horizon, so it is
safe to keep only one unit for that release. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {t r fee : ℕ} {H : Ticket → Prop} {s : Site} {g : GoalSite}

inductive Dormant (k : Fin 3) (x : Ticket) (j : ℕ) (H : Ticket → Prop) : ℕ → ℕ → Prop where
  | virgin (e : H = fun y => Event.owner k y ≠ Event.owner k x) : Dormant k x j H 0 1
  | released {r : ℕ} {d : ℤ} {fee : ℕ} (rel : Release k (Event.path k x) r H d)
      (paid : fee = priorFee d ∨ (j < r+8 ∧ fee = 1)) : Dormant k x j H r fee

theorem Dormant.exposed (h : Dormant k x j H r fee) : Exposed k r H := by
  cases h with
  | virgin e =>
    subst H
    intro a ha n y b hy
    have same : Event.owner k (Wide.replace y a b) = Event.owner k y := by
      apply Fin.ext
      simp only [Event.owner,Wide.owner]
    rw [same]
    exact hy
  | released rel _ => exact rel.ready

theorem Dormant.age (h : Dormant k x j H r fee) (time : r ≤ t)
    (far : distanceAtLeast ((Event.path k x).site t) s g.distance)
    {y : Ticket} (hy : pin k t H s y) (old : 0 < r) : r+8 ≤ t := by
  cases h with
  | virgin _ => omega
  | released rel _ => exact (rel.age time far hy).1

theorem Dormant.price (h : Dormant k x j H r fee) (time : r ≤ t) (le : t ≤ j)
    (hi : t ≤ 44) (far : distanceAtLeast ((Event.path k x).site t) s g.distance) :
    probability (pin k t H s) ≤ probability H * (fee * rate k t g (r == 0)) := by
  cases h with
  | virgin e =>
    subst H
    have swap : pin k t (fun y => Event.owner k y ≠ Event.owner k x) s =
        (fun y => (Event.path k y).site t = s ∧ Event.owner k y ≠ Event.owner k x) :=
      funext fun _ => propext and_comm
    rw [swap,Nat.cast_one,one_mul]
    exact firstActivation k x hi g s far true
  | @released r d w rel paid =>
    have pos := rel.pos
    rw [show (r == 0) = false by simp [Nat.ne_of_gt pos]]
    rcases paid with eq|⟨late,eq⟩
    · rw [eq]
      exact rel.price time (by omega) far
    have zero : probability (pin k t H s) = 0 := by
      unfold probability avg
      rw [sum_eq_zero,zero_div]
      intro y _
      apply if_neg
      intro hy
      have := (rel.age time far hy).1
      omega
    rw [zero]
    exact mul_nonneg (probNN _) (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixReuse
/-! A direct reactivation reaches its goal at the current date,
whereas a pair reaches it one date later. In both cases the old
release precedes the current block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {i : Fin n} {t r fee : ℕ}
variable {H : Ticket → Prop}

theorem Legal.single_age (h : Legal k x y tr) (mem : i ∈ singles tr t)
    (old : Dormant k x j H r fee) (hy : H (y i)) (le : r ≤ t) (pos : 0 < r) :
    r+8 ≤ t := by
  obtain ⟨u,z,rfl,e⟩ := (mem_filter.mp mem).2
  obtain ⟨far,site,_⟩ := serves_pin _ _ _ _ (h.single u i z e).2.2
  cases far
  · exact old.age (g:=.center) le (direct_distance (Event.path k x) u.val false)
      (y:=y i) ⟨hy,site⟩ pos
  · exact old.age (g:=.alternate) le (direct_distance (Event.path k x) u.val true)
      (y:=y i) ⟨hy,site⟩ pos

theorem Legal.pair_age (h : Legal k x y tr) (mem : i ∈ waiting tr (t+1))
    (old : Dormant k x j H r fee) (hy : H (y i)) (le : r ≤ t) (pos : 0 < r) :
    r+8 ≤ t+1 := by
  obtain ⟨u,p,z,e,choice,rfl⟩ := (mem_filter.mp mem).2
  obtain ⟨off,use⟩ := (h.double u p choice).2 z
  have far := pairDistance (Event.path k x) u.val z off use
  rw [e] at far
  split at far
  · exact old.age (g:=.alternate) (Nat.le_succ_of_le le) far (y:=_) ⟨hy,rfl⟩ pos
  · exact old.age (g:=.outer) (Nat.le_succ_of_le le) far (y:=_) ⟨hy,rfl⟩ pos

theorem Legal.reuse (h : Legal k x y tr) (mem : i ∈ newUses tr t)
    (old : Dormant k x j H r fee) (hy : H (y i)) (le : r ≤ t) (pos : 0 < r) :
    r+8 ≤ j ∧ r ≤ t/4*4 := by
  rcases mem_union.mp mem with single|pair
  · have age := Prefix.Exact.Legal.single_age h single old hy le pos
    obtain ⟨u,z,e,_⟩ := (mem_filter.mp single).2
    omega
  · have age := Prefix.Exact.Legal.pair_age h pair old hy le pos
    obtain ⟨u,p,z,e,_⟩ := (mem_filter.mp pair).2
    omega

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixMarkAge
/-! Every nonzero mask belongs to a lane observed in the current block.
This connects the release date comparison to the absence of a prior mark. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n}

theorem test_observed (h : i ∈ (calendar k x y tr).helpers t) :
    i ∈ touched k x y tr t := by
  simp only [calendar] at h
  split at h
  · exact mem_union.mpr (.inl (mem_union.mpr (.inl h)))
  · have e := (mem_filter.mp h).2
    unfold sends atTime at e
    split at e
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,_,false,rfl,e⟩))
    · contradiction

def MarkAge (t : ℕ) (d μ : Fin n → ℕ) :=
  ∀ i, μ i ≠ 0 → t/4*4 < d i

theorem MarkAge.advance {μ : Fin n → ℕ} {r : Row}
    (h : MarkAge t (observed k x y tr t) μ) :
    MarkAge (t+1) (observed k x y tr (t+1))
      (advanceMask r t ((calendar k x y tr).helpers t) μ) := by
  intro i nz
  unfold advanceMask at nz
  split at nz
  · exact (nz rfl).elim
  · rename_i no
    simp only [closing,Bool.or_eq_true,beq_iff_eq] at no
    rw [observed_next,observedAt]
    split
    · omega
    · rename_i off
      have miss : i ∉ (calendar k x y tr).helpers t := fun e => off (test_observed e)
      rw [groupMask,if_neg miss] at nz
      have := h i nz
      omega

theorem Legal.clear (h : Legal k x y tr) {μ : Fin n → ℕ}
    (age : MarkAge t (observed k x y tr t) μ) (use : i ∈ newUses tr t)
    {H : Ticket → Prop} {fee : ℕ} (d : Dormant k x j H (observed k x y tr t i) fee)
    (hy : H (y i)) : μ i = 0 := by
  by_contra nz
  have gt := age i nz
  have le : observed k x y tr t i ≤ t := (lastObs_bound _ _ _).1
  exact gt.not_ge (Prefix.Exact.Legal.reuse h use d hy le (by omega)).2

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixWaiting
/-! A pending observation is charged at its own date. The two new
waiting lanes carry no old marks into that date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n}
variable {μ : Fin n → ℕ} {H : Finset (Fin n)}

theorem Legal.wait_off (h : Legal k x y tr) (hw : i ∈ waiting tr (t+1)) :
    i ∉ touched k x y tr t := by
  have off := Prefix.Exact.Legal.inactive h (mem_union.mpr (.inr hw) : i ∈ newUses tr t)
  intro mem
  have single := (mem_union.mp mem).resolve_left off
  obtain ⟨p,z,pair,_⟩ := waiting_iff.mp hw
  obtain ⟨v,e⟩ := singles_iff.mp single
  rw [pair] at e
  cases e

theorem Legal.wait_clear (h : Legal k x y tr) (r : Row)
    (clear : ∀ i ∈ newUses tr t, μ i = 0)
    (hw : i ∈ waiting tr (t+1)) :
    advanceMask r t ((calendar k x y tr).helpers t) μ i = 0 := by
  have off : i ∉ (calendar k x y tr).helpers t :=
    fun e => Prefix.Exact.Legal.wait_off h hw (test_observed e)
  have z := clear i (mem_union.mpr (.inr hw))
  unfold advanceMask
  split
  · rfl
  · simp [groupMask,off,z]

theorem Legal.wait_unmarked (h : Legal k x y tr) (hw : i ∈ waiting tr t) :
    i ∉ (calendar k x y tr).helpers t := by
  intro mem
  simp only [calendar] at mem
  split at mem
  · exact disjoint_left.mp (busy_disjoint h t) mem hw
  · have send := (mem_filter.mp mem).2
    have use : i ∈ newUses tr t :=
      mem_union.mpr (.inl (singles_iff.mpr ⟨false,send⟩))
    exact Prefix.Exact.Legal.inactive h use (mem_union.mpr (.inr hw))

theorem RankAction.pendingJoins {K L : Finset (Fin n)} {d : Check} {count : ℕ}
    (h : Legal k x y tr) (clear : ∀ i ∈ waiting tr t, μ i = 0)
    (act : RankAction μ K count d ((calendar k x y tr).helpers t) L) :
    RankAction μ K count d ((calendar k x y tr).helpers t)
      (L ∪ joins k x y t (waiting tr t)) := by
  suffices ∀ S ⊆ waiting tr t, RankAction μ K count d ((calendar k x y tr).helpers t) (L ∪ S) from
    this _ (filter_subset _ _)
  intro S
  induction S using Finset.induction_on with
  | empty => simp [act]
  | @insert i S no ih =>
    intro sub
    obtain ⟨mem,s⟩ := insert_subset_iff.mp sub
    rw [union_insert]
    exact (ih s).grow i (clear i mem) (Prefix.Exact.Legal.wait_unmarked h mem)

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixRankState
/-! Maintain the rank component of a physical prefix. Each step may
choose a particular listing of the active lane identities. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ}

structure Ranked (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j)
    (t : ℕ) (s : State) (μ : Fin n → ℕ) (p : ℚ) : Prop where
  registered : Registry (active k x y tr t) μ s.marks
  age : MarkAge t (observed k x y tr t) μ
  waitingClear : ∀ i ∈ waiting tr t, μ i = 0
  calendarEq : Matches j t μ (calendar k x y tr)
  cost : accrued (calendar k x y tr).tests j t ≤ p

theorem ranked_start (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j)
    (s : State) (empty : s.marks = {}) :
    Ranked k x y tr 0 s (fun _ => 0) 1 := by
  constructor
  · rw [empty]
    exact Registry.empty _
  · exact fun _ nz => (nz rfl).elim
  · exact fun _ _ => rfl
  · intro _ b eq
    simpa only [eq,Nat.zero_div,Nat.mul_zero] using current_start (calendar k x y tr) b
  · exact le_of_eq (accrued_zero _ _)

theorem Ranked.advance (z : Ranked k x y tr t s μ p) (legal : Legal k x y tr) (hj : j < 44)
    (le : t ≤ j) (count : s.center = (active k x y tr t).card)
    (clear : ∀ i ∈ newUses tr t, μ i = 0)
    {a d : List (Fin n)} (ids : Tracks (active k x y tr t) μ s.marks a d)
    (v : Move) (test : cohort k x y tr t μ v.check) :
    let r : Row := ⟨Event.width k,n,j⟩
    let m := splitAt μ (survivors k x y tr t) a s.marks
    Ranked k x y tr (t+1) (target r t s m v)
      (advanceMask r t ((calendar k x y tr).helpers t) μ)
      (p * multiplier rankPrice r t s m v) := by
  have act : RankAction μ (survivors k x y tr t) s.center v.check
      ((calendar k x y tr).helpers t) (active k x y tr (t+1)) := by
    rw [count,next_union]
    exact RankAction.pendingJoins legal z.waitingClear test
  have thin := ids.thin (S:=survivors k x y tr t) (filter_subset _ _)
  obtain ⟨reg,matchAt,paid⟩ := rank_advance hj le s v thin act rfl z.calendarEq
  refine ⟨reg,z.age.advance,fun _ e => Prefix.Exact.Legal.wait_clear legal _ clear e,matchAt,
    paid.trans (mul_le_mul_of_nonneg_right z.cost ?_)⟩
  unfold multiplier
  dsimp only
  split <;> positivity

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixCore
/-! The count and rank part of the invariant, evaluated at any
positive completion of the current prefix. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ}

def rowFor (k : Fin 3) (n j : ℕ) : Row := ⟨Event.width k,n,j⟩

structure Core (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j)
    (t : ℕ) (s : State) (μ : Fin n → ℕ) (p : ℚ) : Prop where
  rank : Ranked k x y tr t s μ p
  counts : Entry (rowFor k n j) t s (busy k x y tr t) (observed k x y tr t)
  center : s.center = (active k x y tr t).card

theorem core_start (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) :
    Core k x y tr 0 (startState (active k x y tr 0).card) (fun _ => 0) 1 := by
  refine ⟨ranked_start _ _ _ _ _ rfl,⟨rfl,?_,?_,?_,?_⟩,rfl⟩
  · simp [State.busy,startState,busy,waiting_zero]
  · simp [startState,book,busy,waiting_zero,observed,lastObs_zero]
  · simp [staleSet,observed,lastObs_zero]
  · intro i
    exact le_rfl

def counted (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  book (phase (rowFor k n j) t) (busy k x y tr t) (observed k x y tr t)

structure Accurate (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j)
    (t : ℕ) (v : Move) : Prop where
  center : v.center = (active k x y tr (t+1)).card
  busyCount : v.center + 2*v.pending.toNat = (busy k x y tr (t+1)).card
  added : v.added = (newUses tr t \ counted k x y tr t).card
  check : v.check = decision k x y tr t

theorem Core.advance (z : Core k x y tr t s μ p) (h : Legal k x y tr)
    (hj : j < 44) (le : t ≤ j)
    (rest : ∀ i ∉ busy k x y tr t, ∃ H fee,
      Dormant k x j H (observed k x y tr t i) fee ∧ H (y i))
    {a d : List (Fin n)} (ids : Tracks (active k x y tr t) μ s.marks a d)
    (v : Move) (ok : Accurate k x y tr t v) :
    let r := rowFor k n j
    let m := splitAt μ (survivors k x y tr t) a s.marks
    let S := s.reset r t
    Core k x y tr (t+1) (target r t S m v)
      (advanceMask r t ((calendar k x y tr).helpers t) μ)
      (p * multiplier rankPrice r t S m v) := by
  have clear (i : Fin n) (use : i ∈ newUses tr t) : μ i = 0 := by
    obtain ⟨H,fee,old,hy⟩ := rest i (Prefix.Exact.Legal.inactive h use)
    exact Prefix.Exact.Legal.clear h z.rank.age use old hy
  have test : cohort k x y tr t μ v.check := by rw [ok.check]; exact Prefix.Exact.Legal.decision h le clear
  refine ⟨?_,?_,ok.center⟩
  · have marks : (s.reset (rowFor k n j) t).marks = s.marks := by
      unfold State.reset; split <;> rfl
    have center : (s.reset (rowFor k n j) t).center = (active k x y tr t).card := by
      unfold State.reset; split <;> exact z.center
    have rank : Ranked k x y tr t (s.reset (rowFor k n j) t) μ p :=
      ⟨by rw [marks]; exact z.rank.registered,z.rank.age,z.rank.waitingClear,
        z.rank.calendarEq,z.rank.cost⟩
    have ids' : Tracks (active k x y tr t) μ (s.reset (rowFor k n j) t).marks a d := by
      rw [marks]; exact ids
    have step := rank.advance h hj le center clear ids' v test
    dsimp only at step
    rw [marks] at step
    exact step
  · rw [observed_next]
    exact z.counts.reset.advance z.counts.time _ v (observation_cover _ _ _ _ _)
      ok.busyCount ok.added

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixSizes
/-! The pending and direct join contributions to the next center
count are disjoint. New uses are charged by the fresh lane indicators. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n} {p : Bool → Fin n}

def freshAt (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ)
    (i : Fin n) := decide (i ∉ counted k x y tr t)

theorem single_added (z : Bool) (e : atTime tr t = some (.inl (i,z))) :
    (newUses tr t \ counted k x y tr t).card = (freshAt k x y tr t i).toNat := by
  rw [uses_single e]
  by_cases mem : i ∈ counted k x y tr t
  · simp [freshAt,mem,sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr mem)]
  · rw [sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr mem)]
    simp [freshAt,mem]

theorem pair_added (h : Legal k x y tr) (e : atTime tr t = some (.inr p)) (a : Bool) :
    (newUses tr t \ counted k x y tr t).card =
      (freshAt k x y tr t (p a)).toNat + (freshAt k x y tr t (p (!a))).toNat := by
  have inj : Function.Injective p := by
    unfold atTime at e
    split at e
    · exact pair_injective h _ p e
    · cases e
  have diff : p a ≠ p (!a) := fun eq => (by cases a <;> decide : a ≠ !a) (inj eq)
  have eq : newUses tr t = insert (p a) {p (!a)} := by
    rw [(uses_pair e).1]
    ext i
    cases a <;> simp; grind
  rw [eq]
  let C := counted k x y tr t
  have part : insert (p a) {p (!a)} \ C =
      ({p a} \ C) ∪ ({p (!a)} \ C) := by ext; simp; tauto
  have size (i : Fin n) : ({i} \ C).card = (freshAt k x y tr t i).toNat := by
    by_cases mem : i ∈ C
    · rw [sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr mem)]
      simp [freshAt,show i ∈ counted k x y tr t from mem]
    · rw [sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr mem)]
      simp [freshAt,show i ∉ counted k x y tr t from mem]
  rw [part,card_union_of_disjoint,size,size]
  exact Disjoint.mono sdiff_subset sdiff_subset (disjoint_singleton.mpr diff)

theorem center_next (h : Legal k x y tr) (t : ℕ) :
    (active k x y tr (t+1)).card =
      (survivors k x y tr t).card + (joins k x y t (waiting tr t)).card +
      (joins k x y t (singles tr t)).card := by
  have a : survivors k x y tr t ⊆ active k x y tr t := filter_subset _ _
  have b : joins k x y t (waiting tr t) ⊆ waiting tr t := filter_subset _ _
  have c : joins k x y t (singles tr t) ⊆ singles tr t := filter_subset _ _
  have off : Disjoint (singles tr t) (busy k x y tr t) := disjoint_left.mpr
    fun i hi => Prefix.Exact.Legal.inactive h (mem_union.mpr (.inl hi))
  rw [next_union,union_right_comm,card_union_of_disjoint,card_union_of_disjoint]
  · exact Disjoint.mono a b (busy_disjoint h t)
  · exact Disjoint.mono (union_subset_union a b) c off.symm

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixSingleJoin
/-! The only direct action that increases the center count is a
centered send. An idle or pair date has no new direct observation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ}

def joined (d : Check) : ℕ := if d = .join then 1 else 0

theorem direct_joins (h : Legal k x y tr) (t : ℕ) :
    (joins k x y t (singles tr t)).card = joined (decision k x y tr t) := by
  unfold decision
  cases e : atTime tr t with
  | none =>
    have nil : singles tr t = ∅ := by ext i; simp [singles_iff,e]
    simp only [nil,joins,filter_empty,card_empty]
    split <;> rfl
  | some a =>
    cases a with
    | inr p =>
      have nil : singles tr t = ∅ := by ext i; simp [singles_iff,e]
      simp [nil,joins,joined]
    | inl q =>
      obtain ⟨i,z⟩ := q
      have one : singles tr t = {i} := by ext a; simp [singles_iff,e,eq_comm]
      have eq : joins k x y t (singles tr t) =
          if central k x y i (t+1) then {i} else ∅ := by
        ext a
        rw [one,joins,mem_filter,mem_singleton]
        split <;> simp only [mem_singleton,notMem_empty] <;> grind
      rw [eq]
      cases z
      · by_cases center : central k x y i (t+1) <;> simp [center,joined]
      · have off : ¬central k x y i (t+1) := by
          have lt : t < j := by by_contra no; simp [atTime,no] at e
          have obs := (h.single ⟨t,lt⟩ i true (by simpa [atTime,lt] using e)).2.2
          intro c
          have bad : (Event.path k x).site (t+1) = Sibling (Event.path k x) t := c.symm.trans obs
          rw [Path.follows] at bad
          exact stepDiff _ _ bad
        simp [off,joined]

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixPhysicalMove
/-! The unweighted move descriptor associated with a physical completion.
The integer weights are applied when summing over possible choices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ}

def descriptor (i mode : ℕ) (pending : Bool) (d : Check) (pair : Bool)
    (added : ℕ) (used : Bool) : Move :=
  ⟨i + (mode == 2).toNat + joined d, pair, added,
    pending || decide (d = .leave), d, 1, 0, used⟩

def addedAt (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  let flag := freshAt k x y tr t
  match atTime tr t with
  | none => 0
  | some (.inl (i,_)) => (flag i).toNat
  | some (.inr p) =>
    (flag (p (Event.turn x t))).toNat + (flag (p (!(Event.turn x t)))).toNat

def physicalMove (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  descriptor (survivors k x y tr t).card (modeOf x y tr t) (queued tr t)
    (decision k x y tr t) (paired tr t) (addedAt k x y tr t) (atTime tr t).isSome

theorem accurate_move (h : Legal k x y tr) (t : ℕ) :
    Accurate k x y tr t (physicalMove k x y tr t) := by
  have size : (physicalMove k x y tr t).center = (active k x y tr (t+1)).card := by
    rw [center_next h,direct_joins h,(mode_spec h t).2.2.1]
    have eq (a : ℕ) : (a == 2) = decide (a = 2) := by by_cases h : a = 2 <;> simp [h]
    simp only [physicalMove,descriptor,eq]
  refine ⟨size,?_,?_,rfl⟩
  · rw [size,busy_size h]
    rfl
  · simp only [physicalMove,descriptor,addedAt]
    cases e : atTime tr t with
    | none => simp [uses_idle e]
    | some a =>
      cases a with
      | inl q =>
        obtain ⟨i,z⟩ := q
        exact (single_added z e).symm
      | inr p => exact (pair_added h e (Event.turn x t)).symm

variable {s : State} {μ : Fin n → ℕ} {p : ℚ}
theorem legal_advance (z : Core k x y tr t s μ p) (h : Legal k x y tr)
    (hj : j < 44) (le : t ≤ j)
    (rest : ∀ i ∉ busy k x y tr t, ∃ H fee,
      Dormant k x j H (observed k x y tr t i) fee ∧ H (y i))
    {a d : List (Fin n)} (ids : Tracks (active k x y tr t) μ s.marks a d) :
    let r := rowFor k n j
    let m := splitAt μ (survivors k x y tr t) a s.marks
    let S := s.reset r t
    let v := physicalMove k x y tr t
    Core k x y tr (t+1) (target r t S m v)
      (advanceMask r t ((calendar k x y tr).helpers t) μ)
      (p * multiplier rankPrice r t S m v) :=
  z.advance h hj le rest ids _ (accurate_move h t)

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixGap
/-! Read a signed local displacement from the two child sites. It is
unique whenever the lane is observed, including on a pending date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
open PairPrice
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n}

def gap (k : Fin 3) (x y : Ticket) (r : ℕ) : ℤ :=
  if h : ∃ d : ℤ, d.natAbs ≤ 4 ∧ shifted ((Event.path k x).site r)
      ((Event.path k y).site r) d then h.choose else 0

theorem gap_eq {v : Ticket} {d : ℤ} (small : d.natAbs ≤ 4)
    (site : shifted ((Event.path k x).site t) ((Event.path k v).site t) d) :
    gap k x v t = d := by
  have unique (e : ℤ) (bound : e.natAbs ≤ 4)
      (eq : shifted ((Event.path k x).site t) ((Event.path k v).site t) e) : e = d := by
    unfold shifted Geometry.same at site eq
    omega
  unfold gap
  split
  · rename_i h
    exact unique _ h.choose_spec.1 h.choose_spec.2
  · rename_i no
    exact (no ⟨d,small,site⟩).elim

theorem active_gap (hit : i ∈ active k x y tr t) :
    gap k x (y i) (t+1) = (Event.turn (y i) t).toNat - ((Event.turn x t).toNat : ℤ) := by
  have same := (mem_active.mp hit).2
  unfold central at same
  have bd (c : Bool) : c.toNat ≤ 1 := by cases c <;> decide
  have := bd (Event.turn (y i) t)
  have := bd (Event.turn x t)
  apply gap_eq (by omega)
  rw [Path.follows,Path.follows,same]
  change shifted (Alias29.step _ (Event.turn x t)) (Alias29.step _ (Event.turn (y i) t)) _
  unfold shifted Geometry.same
  simp only [Alias29.step]
  omega

theorem pair_gap (h : Legal k x y tr) {u : Fin j} {p : Bool → Fin n}
    (e : tr u = some (.inr p)) (z : Bool) :
    gap k x (y (p z)) (u.val+2) = PairPrice.delta (Event.turn x u.val) z
      (Event.turn (y (p z)) (u.val+1)) (Event.turn x (u.val+1)) := by
  obtain ⟨off,parent⟩ := (h.double u p e).2 z
  have bound (a b d c : Bool) : (PairPrice.delta a b d c).natAbs ≤ 4 := by
    revert a b d c
    decide +kernel
  exact gap_eq (bound _ _ _ _) (pendingChild _ _ _ _ off parent)

theorem service_gap (h : Legal k x y tr) {u : Fin j} {z : Bool}
    (e : tr u = some (.inl (i,z))) :
    ∃ far, gap k x (y i) (u.val+1) = directLift (Event.turn x u.val) z far ∧
      (Event.path k (y i)).site u.val = directSite (Event.path k x) u.val far ∧
      Event.turn (y i) u.val = serviceBit (Event.turn x u.val) z far := by
  obtain ⟨far,site,bit,lift⟩ := serves_pin _ _ _ _ (h.single u i z e).2.2
  exact ⟨far,gap_eq (by rw [direct_size]; split_ifs <;> decide) lift,site,bit⟩

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixSticky
/-! A late nonzero release cannot be superseded by a later observation.
The bound uses geometry of the full route, independently of the choice
of history events in the proof tree. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t r : ℕ} {i : Fin n}

theorem gap_site {v : Ticket} (nz : gap k x v r ≠ 0) :
    (gap k x v r).natAbs ≤ 4 ∧
    shifted ((Event.path k x).site r) ((Event.path k v).site r) (gap k x v r) := by
  unfold gap at *
  split at nz
  · rename_i h
    rw [dif_pos h]
    exact h.choose_spec
  · contradiction

theorem release_sticks (h : Legal k x y tr)
    (nz : gap k x (y i) r ≠ 0) (late : j < r+8)
    (obs : seen (central k x y i) (logAt tr i) r) (le : r ≤ j+1) :
    observed k x y tr (j+1) i = r := by
  obtain ⟨small,site⟩ := gap_site nz
  have blocked {u : ℕ} (a : r ≤ u) (b : u ≤ j) (g : GoalSite)
      (far : distanceAtLeast ((Event.path k x).site u) ((Event.path k (y i)).site u) g.distance) :
      False := by
    have := (returnFee nz small g (reaches a nz site far)).1
    omega
  have off : ¬ central k x y i r := fun e => nz ((centered_lift small site).mp e)
  apply finalDate_eq le obs
  intro u up seen
  refine last_seen (fun _ => off) ?_ up seen
  intro v log
  cases v with
  | zero => omega
  | succ v =>
    by_contra no
    rcases log with ⟨s,z,rfl,e⟩|⟨s,p,z,rfl,e,rfl⟩
    · obtain ⟨far,_,loc,_⟩ := service_gap h e
      have dist := direct_distance (Event.path k x) s.val far
      rw [←loc] at dist
      cases far
      · exact blocked (by omega : r ≤ s.val) s.isLt.le .center dist
      · exact blocked (by omega : r ≤ s.val) s.isLt.le .alternate dist
    · obtain ⟨absent,serve⟩ := (h.double s p e).2 z
      have dist := pairDistance (Event.path k x) s.val z absent serve
      split at dist
      · exact blocked (by omega : r ≤ s.val+1) s.isLt .alternate dist
      · exact blocked (by omega : r ≤ s.val+1) s.isLt .outer dist

theorem late_observation (h : Legal k x y tr) (le : t ≤ j) (late : j ≤ t+8)
    (hit : i ∈ touched k x y tr t) (big : 2 ≤ (gap k x (y i) (t+1)).natAbs) :
    observed k x y tr (j+1) i = t+1 ∧ i ∉ active k x y tr (j+1) := by
  have nz : gap k x (y i) (t+1) ≠ 0 := by omega
  have fin := release_sticks (i:=i) h nz (by omega) (mem_touched.mp hit) (by omega)
  refine ⟨fin,?_⟩
  intro ha
  have up : j+1 ≤ observed k x y tr (j+1) i :=
    (lastObs_bound _ _ _).2.2 _ le_rfl (mem_active.mp ha).1
  have eq : t = j := by omega
  subst t
  obtain ⟨small,site⟩ := gap_site nz
  exact nz ((centered_lift small site).mp (mem_active.mp ha).2)

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixOffset
/-! Convert the physical displacement to the signed release-frame
coordinate used by the census. Reflection preserves the fee. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n}

theorem touched_gap (h : Legal k x y tr) (hit : i ∈ touched k x y tr t) :
    let d := gap k x (y i) (t+1)
    d.natAbs ≤ 4 ∧ shifted ((Event.path k x).site (t+1))
      ((Event.path k (y i)).site (t+1)) d := by
  suffices ∃ d : ℤ, d.natAbs ≤ 4 ∧ shifted ((Event.path k x).site (t+1))
      ((Event.path k (y i)).site (t+1)) d by
    obtain ⟨d,small,site⟩ := this
    dsimp only
    rw [gap_eq small site]
    exact ⟨small,site⟩
  rcases mem_union.mp hit with busy|single
  · rcases mem_union.mp busy with act|wait
    · have same := (mem_active.mp act).2
      unfold central at same
      let v := Event.path k (y i)
      let w := Event.path k x
      refine ⟨(v.dir t).toNat - ((w.dir t).toNat : ℤ),?_,?_⟩
      · cases v.dir t <;> cases w.dir t <;> decide
      · rw [Path.follows,Path.follows,same]
        unfold shifted Geometry.same
        simp only [Alias29.step,v,w]
        omega
    · obtain ⟨d,site,small⟩ := (pending_small h (mem_filter.mp wait).2).2
      exact ⟨d,small,site⟩
  · obtain ⟨u,z,rfl,e⟩ := (mem_filter.mp single).2
    obtain ⟨far,_,_,site⟩ := serves_pin _ _ _ _ (h.single u i z e).2.2
    exact ⟨_,by rw [direct_size]; split_ifs <;> decide,site⟩

def signedGap (k : Fin 3) (x v : Ticket) (j t : ℕ) :=
  if (Event.path k x).dir j then gap k x v t else -gap k x v t

theorem signed_abs (k : Fin 3) (x v : Ticket) (j t : ℕ) :
    (signedGap k x v j t).natAbs = (gap k x v t).natAbs := by
  unfold signedGap
  split <;> simp

theorem signed_site {v : Ticket} (j : ℕ)
    (site : shifted ((Event.path k x).site t) ((Event.path k v).site t) (gap k x v t)) :
    (releaseFrame (Event.path k x) j t).atSite 0 ((Event.path k v).site t) (signedGap k x v j t) := by
  unfold shifted Geometry.same at site
  cases e : (Event.path k x).dir j <;>
    simp [FrameOf.atSite,releaseFrame,Geometry.orient,Geometry.size,Geometry.same,signedGap,e] <;> omega

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixFlags
/-! Track block flags by witnesses, and translate their final bounds
through the two truncations used in packing a profile. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact

def slot (r : Row) (t : ℕ) := (t + 12 - r.block) / 4

def signal (r : Row) (t : ℕ) (s : State) (v : Move) :=
  r.start ≤ t ∧ (v.extra = true ∨ (r.block ≤ t ∧ (s.center ≠ 0 ∨ v.fresh = true)))

theorem flag_update (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move) (i : ℕ) :
    (target r t s m v).flags.testBit i = true ↔
      s.flags.testBit i = true ∨ (signal r t s v ∧ slot r t = i) := by
  simp only [target]
  split
  · rename_i h
    have ok : signal r t s v := by simpa [signal] using h
    simp [flag,Nat.testBit_two_pow,slot,ok]
  · rename_i h
    have no : ¬signal r t s v := by simpa [signal] using h
    simp [no]

theorem slot_eq (r : Row) {t u : ℕ} (ht : r.start ≤ t) (hu : r.start ≤ u) :
    slot r t = slot r u ↔ t / 4 = u / 4 := by
  unfold slot
  unfold Row.start at ht hu
  unfold Row.block at *
  split at ht <;> split at hu <;> omega

theorem slot_late (r : Row) {t : ℕ} (lt : t ≤ r.last) (late : r.last ≤ t+8) :
    r.start ≤ t ∧ (slot r t = 3 ↔ r.block ≤ t) ∧ slot r t ≤ 3 := by
  unfold slot Row.start Row.block
  split <;> omega

theorem compatible_pack (r : Row) (s : State) (n recent x y z w : ℕ)
    (count : recent = s.count) (bound : recent ≤ n)
    (now : x = (s.flags.testBit 3 || s.center != 0).toNat)
    (prev : y = (s.flags.testBit 2).toNat)
    (older : z ≤ (s.flags.testBit 1).toNat)
    (aligned : r.last = r.block → z = (s.flags.testBit 1).toNat)
    (oldest : w ≤ (r.last%4 == 0 && s.flags.testBit 0).toNat) :
    let a := min n recent
    let h := min a (x+y+z)
    compatible r s a h (min (a-h) w) = true := by
  rw [now,prev]
  simp only [compatible, Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  split <;> omega

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixSignals
/-! Interpret flags as existential witnesses. A new discount is legal
only on dates t ≥ last − 8 and only in an unflagged block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
variable {r : Row} {s : State} {t : ℕ} {E W : ℕ → Prop}

def Signals (r : Row) (t : ℕ) (s : State) (E W : ℕ → Prop) :=
  ∀ i, s.flags.testBit i = true ↔ ∃ u, r.start ≤ u ∧ u < t ∧ slot r u = i ∧
    (E u ∨ (r.block ≤ u ∧ W u))

theorem signals_zero (r : Row) (s : State) (empty : s.flags = 0) (E W : ℕ → Prop) :
    Signals r 0 s E W := by simp [Signals,empty]

theorem Signals.reset (h : Signals r t s E W) : Signals r t (s.reset r t) E W := by
  intro i
  have eq : (s.reset r t).flags = s.flags := by unfold State.reset; split <;> rfl
  rw [eq]
  exact h i

theorem Signals.advance (h : Signals r t s E W) (m : Marks) (v : Move)
    (extra : v.extra = true ↔ E t)
    (work : v.extra = true ∨ s.center ≠ 0 ∨ v.fresh = true ↔ W t) :
    Signals r (t+1) (target r t s m v) E W := by
  intro i
  rw [flag_update,h]
  have now : signal r t s v ↔ r.start ≤ t ∧ (E t ∨ (r.block ≤ t ∧ W t)) := by
    simp only [signal,←work,←extra]
    tauto
  rw [now]
  constructor
  · rintro (⟨u,lo,lt,eq,w⟩|⟨⟨lo,w⟩,eq⟩)
    · exact ⟨u,lo,by omega,eq,w⟩
    · exact ⟨t,lo,by omega,eq,w⟩
  · rintro ⟨u,lo,lt,eq,w⟩
    by_cases e : u = t
    · subst u; exact .inr ⟨⟨lo,w⟩,eq⟩
    · exact .inl ⟨u,lo,by omega,eq,w⟩

theorem rebate_spec (r : Row) (t : ℕ) (s : State) :
    rebate r t s = true ↔ r.last ≤ t+8 ∧ s.flags.testBit (slot r t) = false := by
  simp only [rebate,flag,slot,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  apply and_congr Iff.rfl
  generalize (t+12-r.block)/4 = i
  constructor
  · intro eq
    have z := congrArg (fun x : ℕ => x.testBit i) eq
    simpa using z
  · intro e
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h : i = j
    · subst j; simp [e]
    · simp [h]

theorem Signals.disjoint (h : Signals r t s E W) (le : t ≤ r.last)
    (discount : rebate r t s = true) {u : ℕ} (old : u < t)
    (late : r.last ≤ u+8) (extra : E u) : u / 4 ≠ t / 4 := by
  intro same
  obtain ⟨lt,no⟩ := (rebate_spec _ _ _).mp discount
  have start := (slot_late r le lt).1
  have past := (slot_late r (old.le.trans le) late).1
  have flag := (h _).mpr ⟨u,past,old,(slot_eq r past start).mpr same,.inl extra⟩
  rw [no] at flag
  contradiction

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixWork
/-! A present-block flag means that at least one lane was observed
or was selected to become pending. A pending selection advances to a
real observation by the horizon. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}

def working (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  (touched k x y tr t ∪ waiting tr (t+1)).Nonempty

theorem activation_iff (tr : Trace n j) (t : ℕ) :
    (atTime tr t).isSome = true ↔ (newUses tr t).Nonempty := by
  cases e : atTime tr t with
  | none => simp [uses_idle e]
  | some a =>
    cases a with
    | inl q => obtain ⟨i,z⟩ := q; simp [uses_single e]
    | inr p => simp [(uses_pair e).1]

theorem work_iff (h : Legal k x y tr) (t : ℕ) :
    working k x y tr t ↔ (active k x y tr t).card ≠ 0 ∨
      queued tr t = true ∨ (atTime tr t).isSome = true := by
  have q : (waiting tr t).Nonempty ↔ queued tr t = true := by
    rw [←card_pos,(mode_spec h t).1]
    cases queued tr t <;> decide
  rw [working,touched,busy,union_assoc,←newUses,union_nonempty,union_nonempty,q,
    ←card_pos,activation_iff]
  simp only [Nat.pos_iff_ne_zero, or_assoc]

theorem signal_trace (h : Legal k x y tr) (t : ℕ) (eq : s.center = (active k x y tr t).card) :
    (physicalMove k x y tr t).extra = true ∨ s.center ≠ 0 ∨
      (physicalMove k x y tr t).fresh = true ↔ working k x y tr t := by
  have leave : decision k x y tr t = .leave → (atTime tr t).isSome = true := by
    unfold decision
    cases atTime tr t with
    | some a => simp
    | none => simp only; split <;> simp
  rw [work_iff h,eq]
  simp only [physicalMove,descriptor,Bool.or_eq_true,decide_eq_true_eq]
  tauto

theorem working_observed (w : working k x y tr t) :
    ∃ i, t < observed k x y tr (j+1) i ∨ j < t := by
  obtain ⟨i,mem⟩ := w
  refine ⟨i,?_⟩
  by_cases le : t ≤ j
  · left
    rcases mem_union.mp mem with now|wait
    · exact (lastObs_bound _ _ _).2.2 (t+1) (by omega) (mem_touched.mp now)
    · obtain ⟨u,p,z,e,choice,rfl⟩ := (mem_filter.mp wait).2
      have hit : p z ∈ touched k x y tr (t+1) := mem_union.mpr (.inl (mem_union.mpr (.inr wait)))
      have later : t+2 ≤ observed k x y tr (j+1) (p z) :=
        (lastObs_bound _ _ _).2.2 (t+2) (by omega) (mem_touched.mp hit)
      omega
  · exact .inr (by omega)

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixExtra
/-! The extra-release bit records a displacement of magnitude at least
two, from either a pending outer lane or a direct alternate send. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n}

def extraAt (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  ∃ i ∈ touched k x y tr t, 2 ≤ (gap k x (y i) (t+1)).natAbs

theorem pair_extra (h : Legal k x y tr) (q : queued tr t = true) :
    extraAt k x y tr t := by
  have pos : (waiting tr t).Nonempty := by rw [←card_pos,(mode_spec h t).1,q]; decide
  obtain ⟨i,hit⟩ := pos
  obtain ⟨u,p,z,rfl,e,rfl⟩ := (mem_filter.mp hit).2
  let a := Event.turn x u.val
  have wait : p (!a) ∈ waiting tr (u.val+1) :=
    mem_filter.mpr ⟨mem_univ _,u,p,!a,rfl,e,rfl⟩
  refine ⟨p (!a),mem_union.mpr (.inl (mem_union.mpr (.inr wait))),?_⟩
  rw [pair_gap h e]
  exact (PairPrice.offsets a _ true _).2.2.1

theorem single_extra (h : Legal k x y tr) {u : Fin j} {z : Bool}
    (e : tr u = some (.inl (i,z))) :
    2 ≤ (gap k x (y i) (u.val+1)).natAbs ↔ decision k x y tr u.val = .leave := by
  obtain ⟨far,_,_,offset⟩ := serves_pin _ _ _ _ (h.single u i z e).2.2
  have small : (directLift (Event.turn x u.val) z far).natAbs ≤ 4 := by
    rw [direct_size]; split_ifs <;> decide
  have lift := gap_eq small offset
  have eq : central k x y i (u.val+1) ↔ directLift (Event.turn x u.val) z far = 0 :=
    centered_lift small offset
  have choice : atTime tr u.val = some (.inl (i,z)) := by simpa [atTime,u.isLt] using e
  rw [lift,direct_size,decision,choice]
  simp only [eq]
  cases z <;> cases far <;> cases Event.turn x u.val <;> decide

theorem move_extra (h : Legal k x y tr) (t : ℕ) :
    (physicalMove k x y tr t).extra = true ↔ extraAt k x y tr t := by
  simp only [physicalMove,descriptor,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (q|e)
    · exact pair_extra h q
    unfold decision at e
    cases choice : atTime tr t with
    | none => rw [choice] at e; simp only at e; split at e <;> contradiction
    | some a =>
      rw [choice] at e
      cases a with
      | inr p => cases e
      | inl a =>
        obtain ⟨i,z⟩ := a
        refine ⟨i,mem_union.mpr (.inr (singles_iff.mpr ⟨z,choice⟩)),?_⟩
        have lt : t < j := by by_contra no; simp [atTime,no] at choice
        have used : tr ⟨t,lt⟩ = some (.inl (i,z)) := by simpa [atTime,lt] using choice
        apply (single_extra h used).mpr
        simpa only [decision,choice] using e
  · rintro ⟨i,mem,big⟩
    rcases mem_union.mp mem with busy|single
    · rcases mem_union.mp busy with act|wait
      · rw [active_gap act] at big
        have small (a b : Bool) : ((a.toNat : ℤ) - b.toNat).natAbs ≤ 1 := by
          revert a b; decide +kernel
        exact (show False from (by decide : ¬ (2:ℕ) ≤ 1) (big.trans (small _ _))).elim
      · left
        have pos := card_pos.mpr (show (waiting tr t).Nonempty from ⟨_,wait⟩)
        rw [(mode_spec h t).1] at pos
        cases e : queued tr t <;> simp [e] at pos ⊢
    · obtain ⟨u,z,rfl,e⟩ := (mem_filter.mp single).2
      exact .inr ((single_extra h e).mp big)

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixFlagEnd
/-! Terminal interpretation of the flags. An earlier flag records that
there was an extra, even if its lane was subsequently reactivated. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
variable {r : Row} {s : State} {E W : ℕ → Prop}

theorem Signals.older (h : Signals r (r.last+1) s E W) (lo : 12 ≤ r.last)
    {i : ℕ} (hi : i < 3) (included : i = 0 → r.last%4 < 2) :
    s.flags.testBit i = true ↔
      ∃ u, r.block - 4*(3-i) ≤ u ∧ u < r.block - 4*(2-i) ∧ E u := by
  rw [h]
  have bounds (u : ℕ) : r.start ≤ u ∧ u < r.last+1 ∧ slot r u = i ↔
      r.block - 4*(3-i) ≤ u ∧ u < r.block - 4*(2-i) := by
    unfold slot Row.start Row.block
    split <;> omega
  constructor
  · rintro ⟨u,st,lt,eq,e⟩
    obtain ⟨a,b⟩ := (bounds u).mp ⟨st,lt,eq⟩
    exact ⟨u,a,b,e.resolve_right (fun w => by have := w.1; omega)⟩
  · rintro ⟨u,a,b,e⟩
    obtain ⟨st,lt,eq⟩ := (bounds u).mpr ⟨a,b⟩
    exact ⟨u,st,lt,eq,.inl e⟩

theorem Signals.current (h : Signals r (r.last+1) s E W) (sub : ∀ u, E u → W u) :
    s.flags.testBit 3 = true ↔ ∃ u, r.block ≤ u ∧ u ≤ r.last ∧ W u := by
  rw [h]
  constructor
  · rintro ⟨u,st,lt,eq,e⟩
    have le : r.block ≤ u := by unfold slot at eq; omega
    exact ⟨u,le,by omega,e.elim (sub u) And.right⟩
  · rintro ⟨u,le,lt,w⟩
    have late : r.last ≤ u+8 := by unfold Row.block at le; omega
    obtain ⟨st,eq,_⟩ := slot_late r lt late
    exact ⟨u,st,by omega,eq.mpr le,.inr ⟨le,w⟩⟩

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixPack
/-! A profile may lose older extras, but releases in the last eight
transitions are permanent. Translate this sandwich to compatibility. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open scoped Classical
noncomputable section

def present (P : Prop) := if P then 1 else 0

def windowBit (r : Row) (F : ℕ → Prop) (i : ℕ) :=
  present (∃ u, r.block - 4*(3-i) ≤ u ∧ u < r.block - 4*(2-i) ∧ F u)

variable {r : Row} {s : State} {E W F : ℕ → Prop}

theorem Signals.upper (h : Signals r (r.last+1) s E W) (lo : 12 ≤ r.last)
    (sub : ∀ u, F u → E u) {i : ℕ} (hi : i < 3) (ok : i = 0 → r.last%4 < 2) :
    windowBit r F i ≤ (s.flags.testBit i).toNat := by
  unfold windowBit present
  split
  · rename_i w
    obtain ⟨u,a,b,e⟩ := w
    rw [(h.older lo hi ok).mpr ⟨u,a,b,sub u e⟩]
    exact le_rfl
  · exact Nat.zero_le _

theorem Signals.permanent (h : Signals r (r.last+1) s E W) (lo : 12 ≤ r.last)
    (sub : ∀ u, F u → E u) (late : ∀ u ≤ r.last, r.last ≤ u+8 → E u → F u)
    {i : ℕ} (which : i = 2 ∨ (i = 1 ∧ r.last = r.block)) :
    windowBit r F i = (s.flags.testBit i).toNat := by
  refine le_antisymm (h.upper lo sub (by omega) (by omega)) ?_
  cases e : s.flags.testBit i with
  | false => exact Nat.zero_le _
  | true =>
    obtain ⟨u,a,b,hit⟩ := (h.older lo (i:=i) (by omega) (by omega)).mp e
    unfold windowBit present
    unfold Row.block at *
    rw [if_pos (show ∃ v, _ from ⟨u,a,b,late u (by omega) (by omega) hit⟩)]
    exact le_rfl

theorem Signals.pack (h : Signals r (r.last+1) s E W) (lo : 12 ≤ r.last)
    (sub : ∀ u, F u → E u) (late : ∀ u ≤ r.last, r.last ≤ u+8 → E u → F u)
    (n recent x : ℕ) (count : recent = s.count) (bound : recent ≤ n)
    (now : x = (s.flags.testBit 3 || s.center != 0).toNat) :
    let a := min n recent
    let b := min a (x + windowBit r F 2 + windowBit r F 1)
    let c := min (a-b) (if r.last%4 = 0 then windowBit r F 0 else 0)
    compatible r s a b c = true := by
  refine compatible_pack r s n recent x (windowBit r F 2) (windowBit r F 1)
    (if r.last%4 = 0 then windowBit r F 0 else 0) count bound now
    (h.permanent lo sub late (.inl rfl)) (h.upper lo sub (by decide) (by omega))
    (fun eq => h.permanent lo sub late (.inr ⟨rfl,eq⟩)) ?_
  split
  · rename_i eq
    simpa only [eq,beq_self_eq_true,Bool.true_and] using h.upper lo sub (i:=0) (by decide) (by omega)
  · exact Nat.zero_le _

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixTail
/-! Interpret the final flags using the last observation of each lane.
An old flag can outlive its release. On the compulsory dates it cannot. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {s : State} {t : ℕ} {i : Fin n}

def finalExtra (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  ∃ i ∉ active k x y tr (j+1), observed k x y tr (j+1) i = t+1 ∧
    2 ≤ (gap k x (y i) (t+1)).natAbs

theorem final_touch (eq : observed k x y tr (j+1) i = t+1) :
    t ≤ j ∧ i ∈ touched k x y tr t := by
  have facts := lastObs_bound (central k x y i) (logAt tr i) (j+1)
  unfold observed at eq
  rw [eq] at facts
  exact ⟨Nat.le_of_succ_le_succ facts.1,mem_touched.mpr facts.2.1⟩

theorem final_sub (e : finalExtra k x y tr t) : extraAt k x y tr t := by
  obtain ⟨i,_,eq,big⟩ := e
  exact ⟨i,(final_touch eq).2,big⟩

theorem final_late (h : Legal k x y tr) (le : t ≤ j) (late : j ≤ t+8)
    (e : extraAt k x y tr t) : finalExtra k x y tr t := by
  obtain ⟨i,hit,big⟩ := e
  obtain ⟨eq,off⟩ := late_observation h le late hit big
  exact ⟨i,off,eq,big⟩

def Recorded (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j)
    (t : ℕ) (s : State) :=
  Signals (rowFor k n j) t s (extraAt k x y tr) (working k x y tr)

theorem Recorded.step (h : Recorded k x y tr t s) (legal : Legal k x y tr)
    (eq : s.center = (active k x y tr t).card) (m : Marks) :
    let r := rowFor k n j
    Recorded k x y tr (t+1) (target r t (s.reset r t) m (physicalMove k x y tr t)) := by
  have center : (s.reset (rowFor k n j) t).center = (active k x y tr t).card := by
    unfold State.reset; split <;> exact eq
  exact Signals.advance (Signals.reset h) m _ (move_extra legal t) (signal_trace legal t center)

theorem Recorded.last (h : Recorded k x y tr (j+1) s) :
    s.flags.testBit 3 = true ↔ ∃ i, (rowFor k n j).block < observed k x y tr (j+1) i := by
  have sub (u : ℕ) (e : extraAt k x y tr u) : working k x y tr u := by
    obtain ⟨i,mem,_⟩ := e
    exact ⟨i,mem_union.mpr (.inl mem)⟩
  rw [Signals.current h sub]
  constructor
  · rintro ⟨u,lo,le,w⟩
    obtain ⟨i,hi⟩ := working_observed w
    exact ⟨i,lt_of_le_of_lt lo (hi.resolve_right (not_lt.mpr le))⟩
  · rintro ⟨i,hi⟩
    cases eq : observed k x y tr (j+1) i with
    | zero => omega
    | succ u =>
      obtain ⟨le,mem⟩ := final_touch eq
      exact ⟨u,by omega,le,i,mem_union.mpr (.inl mem)⟩

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixWindows
/-! The recent count splits over disjoint windows of final releases.
Companions are counted in the current block only. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset
variable {n : ℕ} {C R : Finset (Fin n)} {d : Fin n → ℕ} {r : Row}

def segment (R : Finset (Fin n)) (d : Fin n → ℕ) (a b : ℕ) :=
  R.filter fun i => a < d i ∧ d i ≤ b

theorem book_segment (lanes : ∀ i, i ∈ R ↔ i ∉ C ∧ 0 < d i) {a b : ℕ} (le : a ≤ b) :
    (book a C d).card = (book b C d).card + (segment R d a b).card := by
  have eq : book a C d = book b C d ∪ segment R d a b := by
    ext i
    simp only [mem_union,segment,mem_filter,lanes,mem_book]
    by_cases h : i ∈ C
    · simp [h]
    · simp only [h,false_or,not_false_eq_true,true_and]
      omega
  rw [eq]
  apply card_union_of_disjoint
  apply disjoint_left.mpr
  intro i hi h
  obtain ⟨hr,_,up⟩ := mem_filter.mp h
  exact (mem_book.mp hi).elim (lanes i |>.mp hr).1 (not_lt.mpr up)

theorem book_current (lanes : ∀ i, i ∈ R ↔ i ∉ C ∧ 0 < d i)
    (up : ∀ i, d i ≤ r.last+1) :
    book r.block C d = C ∪ segment R d r.block (r.last+1) := by
  ext i
  simp only [mem_union,mem_book,segment,mem_filter,lanes]
  by_cases h : i ∈ C
  · simp [h]
  · simp only [h,false_or,not_false_eq_true,true_and,up,and_true]
    omega

theorem recent_eq (lanes : ∀ i, i ∈ R ↔ i ∉ C ∧ 0 < d i)
    (up : ∀ i, d i ≤ r.last+1) :
    let b := r.block
    (book r.start C d).card =
      (C ∪ segment R d b (r.last+1)).card +
      (segment R d (b-4) b).card + (segment R d (b-8) (b-4)).card +
      if r.last%4 < 2 then (segment R d (b-12) (b-8)).card else 0 := by
  have x := book_segment lanes (show r.block-4 ≤ r.block by omega)
  have y := book_segment lanes (show r.block-8 ≤ r.block-4 by omega)
  have z := book_segment lanes (show r.block-12 ≤ r.block-8 by omega)
  dsimp only
  rw [←book_current lanes up,Row.start]
  split <;> omega

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixCompatible
/-! Translate the count and signal invariant into the compatibility
test of the integer fold, using the exact final release data. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

def finalCount (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (z : ℕ) :=
  (book z (active k x y tr (j+1)) (observed k x y tr (j+1))).card

theorem final_active (h : i ∈ active k x y tr (j+1)) :
    observed k x y tr (j+1) i = j+1 := by
  apply le_antisymm (lastObs_bound _ _ _).1
  exact (lastObs_bound _ _ _).2.2 _ le_rfl (mem_active.mp h).1

theorem final_count (c : Core k x y tr (j+1) s μ p) :
    finalCount k x y tr (rowFor k n j).start = s.count := by
  have eq : entryPhase (rowFor k n j) (j+1) = (rowFor k n j).start := by
    unfold entryPhase rowFor Row.start Row.block
    dsimp only
    split_ifs <;> omega
  have count := c.counts.count
  rw [eq,busy,waiting_done,union_empty] at count
  exact count.symm

theorem final_now (c : Core k x y tr (j+1) s μ p) (flags : Recorded k x y tr (j+1) s) :
    present (0 < finalCount k x y tr (rowFor k n j).block) =
      (s.flags.testBit 3 || s.center != 0).toNat := by
  have eq : 0 < finalCount k x y tr (rowFor k n j).block ↔
      (s.flags.testBit 3 || s.center != 0) = true := by
    simp only [finalCount,card_pos,book,union_nonempty,filter_nonempty_iff,mem_univ,
      true_and,Bool.or_eq_true,bne_iff_ne,c.center,flags.last]
    rw [←card_pos,Nat.pos_iff_ne_zero,or_comm]
  unfold present
  rw [eq]
  cases s.flags.testBit 3 <;> cases (s.center != 0) <;> simp

theorem final_compatible (legal : Legal k x y tr) (lo : 12 ≤ j)
    (c : Core k x y tr (j+1) s μ p) (flags : Recorded k x y tr (j+1) s) :
    let r := rowFor k n j
    let count := finalCount k x y tr r.start
    let now := present (0 < finalCount k x y tr r.block)
    let bit := windowBit r (finalExtra k x y tr)
    let a := min n count
    let b := min a (now + bit 2 + bit 1)
    let m := min (a-b) (if j%4 = 0 then bit 0 else 0)
    compatible r s a b m = true := by
  have bound : finalCount k x y tr (rowFor k n j).start ≤ n := by
    unfold finalCount
    simpa using card_le_univ (book (rowFor k n j).start (active k x y tr (j+1))
      (observed k x y tr (j+1)))
  exact Signals.pack (r:=rowFor k n j) flags lo (fun _ => final_sub)
    (fun _ => final_late legal) n _ _ (final_count c) bound (final_now c flags)

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixDiscounts
/-! An injected family of discounts. Store the final observation date
of each discounted lane. The permanence lemma makes this independent
of every future choice. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {s : State} {t : ℕ} {D : Finset (Fin n)}
variable {i : Fin n}

def discountBlock (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (i : Fin n) :=
  (observed k x y tr (j+1) i - 1) / 4

structure Discounts (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j)
    (t : ℕ) (D : Finset (Fin n)) : Prop where
  dates : ∀ i ∈ D, ∃ u < t, j ≤ u+8 ∧ i ∈ touched k x y tr u ∧
    2 ≤ (gap k x (y i) (u+1)).natAbs ∧ observed k x y tr (j+1) i = u+1 ∧
    i ∉ active k x y tr (j+1)
  distinct : Set.InjOn (discountBlock k x y tr) ↑D

theorem Discounts.none (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) :
    Discounts k x y tr 0 ∅ := by constructor <;> simp

theorem Discounts.skip (d : Discounts k x y tr t D) : Discounts k x y tr (t+1) D := by
  refine ⟨?_,d.distinct⟩
  intro i mem
  obtain ⟨u,lt,w⟩ := d.dates i mem
  exact ⟨u,by omega,w⟩

theorem Discounts.add (d : Discounts k x y tr t D) (h : Legal k x y tr)
    (st : Recorded k x y tr t s) (le : t ≤ j) (disc : rebate (rowFor k n j) t s = true)
    (hit : i ∈ touched k x y tr t) (big : 2 ≤ (gap k x (y i) (t+1)).natAbs) :
    Discounts k x y tr (t+1) (insert i D) := by
  have late : j ≤ t+8 := (rebate_spec _ _ _).mp disc |>.1
  obtain ⟨eq,off⟩ := late_observation h le late hit big
  have sep (v : Fin n) (hv : v ∈ D) :
      discountBlock k x y tr v ≠ discountBlock k x y tr i := by
    obtain ⟨u,lt,old,mem,b,e,_⟩ := d.dates v hv
    rw [discountBlock,discountBlock,e,eq,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact Signals.disjoint st le disc lt old ⟨v,mem,b⟩
  constructor
  · intro v hv
    rcases mem_insert.mp hv with rfl|m
    · exact ⟨t,by omega,late,hit,big,eq,off⟩
    · exact d.skip.dates v m
  · intro v hv w hw e
    rcases mem_insert.mp hv with rfl|mv <;> rcases mem_insert.mp hw with rfl|mw
    · rfl
    · exact (sep _ mw e.symm).elim
    · exact (sep _ mv e).elim
    · exact d.distinct mv mw e

theorem Discounts.current (d : Discounts k x y tr t D) (le : t ≤ j+1) (mem : i ∈ D) :
    observed k x y tr t i = observed k x y tr (j+1) i ∧
    j < observed k x y tr t i + 8 := by
  obtain ⟨u,lt,late,hit,_,eq,_⟩ := d.dates i mem
  have ub : observed k x y tr t i ≤ observed k x y tr (j+1) i := lastObs_mono _ _ le
  have lb : u+1 ≤ observed k x y tr t i := (lastObs_bound _ _ _).2.2 _ lt (mem_touched.mp hit)
  omega

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixAccount
/-! Account for each lane's release fee while it remains inactive.
A pending lane has already spent its old fee, even though the new
release will only be observed on the following date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {D D' : Finset (Fin n)}
variable {i : Fin n}

def owed (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ)
    (D : Finset (Fin n)) (i : Fin n) : ℕ :=
  let r := observed k x y tr t i
  if i ∈ busy k x y tr t ∨ r = 0 ∨ i ∈ D then 1 else priorFee (gap k x (y i) r)

def releaseCost (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (t : ℕ)
    (D : Finset (Fin n)) (i : Fin n) : ℕ :=
  let d := gap k x (y i) (t+1)
  if d = 0 ∨ i ∈ D then 1 else priorFee d

theorem owed_busy (D : Finset (Fin n)) (h : i ∈ busy k x y tr t) :
    owed k x y tr t D i = 1 := by simp [owed,h]

theorem owed_next (h : Legal k x y tr) (D : Finset (Fin n)) (hit : i ∈ touched k x y tr t) :
    owed k x y tr (t+1) D i = releaseCost k x y t D i := by
  have time : observed k x y tr (t+1) i = t+1 := by rw [observed_next,observedAt,if_pos hit]
  have off : i ∉ waiting tr (t+1) := fun w => Prefix.Exact.Legal.wait_off h w hit
  obtain ⟨small,site⟩ := touched_gap h hit
  have eq : central k x y i (t+1) ↔ gap k x (y i) (t+1) = 0 := centered_lift small site
  have busyEq : i ∈ busy k x y tr (t+1) ↔ gap k x (y i) (t+1) = 0 := by
    simp only [busy,mem_union,off,or_false,active_next,hit,true_and,eq]
  simp only [owed,time,busyEq,releaseCost,Nat.succ_ne_zero,false_or]

theorem owed_carry (same : ∀ i ∉ touched k x y tr t, i ∈ D' ↔ i ∈ D)
    (off : i ∉ busy k x y tr t ∪ newUses tr t) :
    owed k x y tr (t+1) D' i = owed k x y tr t D i := by
  have off0 := (not_or.mp (mt mem_union.mpr off)).1
  rw [←observation_cover] at off
  obtain ⟨off1,miss⟩ := not_or.mp (mt mem_union.mpr off)
  have time : observed k x y tr (t+1) i = observed k x y tr t i := by
    rw [observed_next,observedAt,if_neg miss]
  simp only [owed,time,off0,off1,same i miss]

theorem account (h : Legal k x y tr)
    (same : ∀ i ∉ touched k x y tr t, i ∈ D' ↔ i ∈ D) :
    (∏ i, (owed k x y tr (t+1) D' i : ℚ)) *
      (∏ i ∈ newUses tr t, (owed k x y tr t D i : ℚ)) =
    (∏ i, (owed k x y tr t D i : ℚ)) *
      ∏ i ∈ touched k x y tr t, (releaseCost k x y t D' i : ℚ) := by
  refine fee_transfer _ _ _ _ _ _ _ (observation_cover k x y tr t)
    (disjoint_left.mpr fun i b a => Prefix.Exact.Legal.inactive h a b) ?_ ?_ ?_ ?_
  · intro i hi; rw [owed_busy _ hi,Nat.cast_one]
  · intro i hi; rw [owed_busy _ hi,Nat.cast_one]
  · intro i hi; rw [owed_next h _ hi]
  · intro i hi; rw [owed_carry same hi]

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixNested
/-! Rearrange the Bellman operator in the same order as exposure of the
survivor set and of the pending pair. Pull out binomial multiplicities. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact

theorem mul_list_sum (q : ℚ) (l : List ℚ) :
    q * l.sum = (l.map (q * ·)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.sum_cons,List.map_cons,mul_add,ih]

theorem sum_bind {A B : Type} (l : List A) (g : A → List B) (f : B → ℚ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,ih]

variable (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)

def reward (m : Marks) (v : Move) :=
  amount price r t s m v * f (target r t s m v)

theorem reward_scale (m : Marks) (w : ℕ) (v : Move) :
    reward price r t f s m (scaleMove w v) = w * reward price r t f s m v := by
  unfold reward amount
  change (↑(w*v.weight) : ℚ) / 2^v.shift * multiplier price r t s m v *
    f (target r t s m v) = _
  simp only [Nat.cast_mul,mul_div_assoc,mul_assoc]

def afterThin (split : Marks) (a : ℕ) : ℚ :=
  let m := {split with retired := split.retired ++ s.marks.retired}
  let i := a + m.active.length
  if t == r.last && i != s.center then 0 else
    ((List.range (if s.pending then 3 else 1)).map fun mode =>
      ((moves r t s i 1 mode).map (reward price r t f s m)).sum).sum

theorem moves_scale_sum (m : Marks) (i w mode : ℕ) :
    ((moves r t s i w mode).map (reward price r t f s m)).sum =
      w * ((moves r t s i 1 mode).map (reward price r t f s m)).sum := by
  have h := scale_moves r t s i w 1 mode
  rw [Nat.mul_one] at h
  rw [h,List.map_map,mul_list_sum]
  simp only [Function.comp_def,reward_scale,List.map_map]

theorem step_nested (source : State) (eq : source.reset r t = s) :
    step price r t f source =
      let anon := s.center - s.marks.active.length
      ((splitMarks s.marks.active).map fun m =>
        ((List.range (anon+1)).map fun a =>
          (choose anon a : ℚ) * afterThin price r t f s m a).sum).sum := by
  unfold step expand stepValue
  rw [eq]
  dsimp only
  rw [sum_bind]
  apply congrArg List.sum
  apply congrArg (fun g => List.map g _)
  funext m
  rw [sum_bind]
  apply congrArg List.sum
  apply congrArg (fun g => List.map g _)
  funext a
  unfold afterThin
  dsimp only
  split
  · simp
  rw [sum_bind,mul_list_sum,List.map_map]
  apply congrArg List.sum
  apply congrArg (fun g => List.map g _)
  funext mode
  rw [List.map_map]
  exact moves_scale_sum price r t f s _ _ _ _

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixUnitReward
/-! Normalize the Bellman summands so that the pending-pair average
and per-site probabilities can be applied outside the continuation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact

def unitMove (v : Move) : Move := {v with weight := 1,shift := 0}

def resume (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (m : Marks) (v : Move) := multiplier price r t s m v * f (target r t s m v)

theorem resume_nn (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (m : Marks) (v : Move) (nn : ∀ z, 0 ≤ f z) : 0 ≤ resume price r t f s m v := by
  apply mul_nonneg _ (nn _)
  unfold multiplier
  dsimp only
  split <;> positivity

theorem normalize_reward (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (m : Marks) (v : Move) :
    reward price r t f s m v =
      (v.weight / (2:ℚ)^v.shift) * resume price r t f s m (unitMove v) := by
  rw [reward,amount,mul_assoc]
  rfl

def unitRate (n : ℕ) : ℚ := (n : ℚ) / 2^48

theorem norm_idle (k w : ℕ) :
    (2:ℚ)^k * ((w:ℚ)/2^(k+2)) = (w:ℚ)/4 := by
  rw [pow_add]
  field_simp
  ring

theorem norm_half (k w a : ℕ) :
    (2:ℚ)^k * (↑(w*a) / (2:ℚ)^(k+2+49)) = (w:ℚ)/4 * (unitRate a / 2) := by
  rw [Nat.cast_mul,pow_add,pow_add,unitRate]
  field_simp
  ring

theorem norm_leave (k w a : ℕ) (discount : Bool) :
    (2:ℚ)^k * (↑(w*a) / (2:ℚ)^(k+2+48+discount.toNat)) =
      (w:ℚ)/4 * (unitRate a / 2 * (if discount then 1 else 2)) := by
  cases discount <;> simp only [Nat.cast_mul,pow_add,unitRate,Bool.toNat_true,
    Bool.toNat_false,if_true,Bool.false_eq_true,if_false] <;> field_simp <;> ring

theorem norm_pair (k w a b : ℕ) :
    (2:ℚ)^k * (↑(w*a*b) / (2:ℚ)^(k+2+96)) =
      (w:ℚ)/4 * (unitRate a * unitRate b) := by
  simp only [Nat.cast_mul,pow_add,unitRate]
  field_simp
  ring

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixBudgets
/-! Budgets for the three direct outcomes and for ordered pairs.
The two visits have the same continuation and share one summand. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
variable (s : State) (next : ℕ)

def visitMove (a : Bool) := Move.mk next false a.toNat s.pending .skip 1 0 true
def leaveMove (next : ℕ) (a : Bool) := Move.mk next false a.toNat true .leave 1 0 true
def joinMove (a : Bool) := Move.mk (next+1) false a.toNat s.pending .join 1 0 true
def pairMove (a c : Bool) := Move.mk next true (a.toNat+c.toNat) s.pending .skip 1 0 true

def directSum (near far : ℕ) (discount a : Bool) (F : Move → ℚ) :=
  (unitRate near + unitRate far) / 2 * F (visitMove s next a) +
  unitRate far / 2 * (if discount then 1 else 2) * F (leaveMove next a) +
  unitRate near / 2 * F (joinMove s next a)

def pairSum (inner outer : ℕ) (a c : Bool) (F : Move → ℚ) :=
  unitRate inner * unitRate outer * F (pairMove s next a c)

def directList (near far w : ℕ) (discount a : Bool) :=
  let d := s.center + 2
  [Move.mk next false a.toNat s.pending .skip (w*(near+far)) (d+49) true,
   Move.mk next false a.toNat true .leave (w*far) (d+48+discount.toNat) true,
   Move.mk (next+1) false a.toNat s.pending .join (w*near) (d+49) true]

def pairList (inner outer w : ℕ) (a c : Bool) :=
  [Move.mk next true (a.toNat+c.toNat) s.pending .skip (w*inner*outer) (s.center+2+96) true]

variable (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (m : Marks)

def normSum (l : List Move) := (2:ℚ)^s.center * (l.map (reward price r t f s m)).sum

theorem direct_sum (near far w : ℕ) (discount a : Bool) :
    normSum s price r t f m (directList s next near far w discount a) =
      (w:ℚ)/4 * directSum s next near far discount a (resume price r t f s m) := by
  simp only [normSum,directList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    normalize_reward,mul_add,←mul_assoc]
  rw [←Nat.mul_add,norm_half,norm_leave,norm_half]
  have add : unitRate (near+far) = unitRate near + unitRate far := by
    rw [unitRate,Nat.cast_add,add_div]; rfl
  rw [add]
  unfold directSum visitMove leaveMove joinMove unitMove
  ring

theorem pair_sum (inner outer w : ℕ) (a c : Bool) :
    normSum s price r t f m (pairList s next inner outer w a c) =
      (w:ℚ)/4 * pairSum s next inner outer a c (resume price r t f s m) := by
  simp only [normSum,pairList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    normalize_reward,←mul_assoc]
  rw [norm_pair,mul_assoc]
  rfl

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixActivate
/-! Decomposition of the fresh and counted branches of activation,
including the age checks and the pool adjustment for an ordered pair. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact

def sumTwo (f : Bool → ℚ) := f false + f true

def enabled (r : Row) (t : ℕ) (a : Bool) (gap : ℕ) :=
  a || (if t < r.start then t else t-r.start) >= gap

def restCount (r : Row) (s : State) (a c : Bool) :=
  s.slots r c - (a == c).toNat

def activation (r : Row) (t : ℕ) (s : State) (i next : ℕ) (a : Bool) (F : Move → ℚ) :=
  let size := s.slots r a
  if size = 0 then 0 else
  (if enabled r t a 9 then directSum s next (s.total r t a t 2049 size)
    (s.total r t a t 1024 size) (rebate r t s && !s.pending) a F else 0) +
  if i == s.center && enabled r t a 8 then
    sumTwo fun c =>
      let rest := restCount r s a c
      if enabled r t c 8 && rest > 0 then
        pairSum s next (s.total r t a (t+1) 1024 size)
          (s.total r t c (t+1) 1023 rest) a c F
      else 0
  else 0

variable (s : State) (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (m : Marks)

theorem norm_append (l u : List Move) :
    normSum s price r t f m (l ++ u) =
      normSum s price r t f m l + normSum s price r t f m u := by
  rw [normSum,normSum,normSum,List.map_append,List.sum_append,mul_add]

@[simp] theorem norm_nil : normSum s price r t f m [] = 0 := by simp [normSum]

theorem norm_two (g : Bool → List Move) :
    normSum s price r t f m ([false,true].flatMap g) =
      sumTwo fun c => normSum s price r t f m (g c) := by
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,sumTwo,norm_append]

theorem activate_sum (i next w : ℕ) (a : Bool) :
    normSum s price r t f m (activate r t s i next w a) =
      (w:ℚ)/4 * activation r t s i next a (resume price r t f s m) := by
  unfold activate activation enabled restCount
  dsimp only
  split
  · simp
  generalize (if t < r.start then t else t-r.start) = age
  rw [norm_append,mul_add ((w:ℚ)/4)]
  congr 1
  · split
    · exact direct_sum s next price r t f m _ _ _ _ _
    · simp
  · split
    · rw [norm_two]
      have scale (q : ℚ) (g : Bool → ℚ) : q * sumTwo g = sumTwo (fun c => q * g c) :=
        mul_add _ _ _
      rw [scale]
      apply congrArg sumTwo
      funext c
      split
      · exact pair_sum s next price r t f m _ _ _ _ _
      · simp
    · simp

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixBox
/-! Price a route sum on full tickets, partitioned into independent
target and helper events. The target directions are still fresh. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Prefix.Exact

abbrev Bill (n : ℕ) := Ticket → (Fin n → Ticket) → ℚ
abbrev Conditions (n : ℕ) := Fin n → Ticket → Prop

def chargeOn (B : Bill n) (P : Ticket → Prop) (H : Conditions n) : ℚ :=
  avg (fun x => avg (fun y => if P x ∧ history H y then B x y else 0))

def weight (P : Ticket → Prop) (H : Conditions n) : ℚ :=
  probability P * probability (history H)

theorem constantCharge (P : Ticket → Prop) (H : Conditions n) (u : ℚ) :
    chargeOn (fun _ _ => u) P H = weight P H * u := by
  have split (x : Ticket) (y : Fin n → Ticket) :
      (if P x ∧ history H y then u else 0) = (u * Masks.ind (P x)) * Masks.ind (history H y) := by
    by_cases h : P x <;> by_cases g : history H y <;> simp [h,g,Masks.ind]
  unfold chargeOn weight probability
  simp_rw [split,avgTimes]
  have e (x : Ticket) : u * Masks.ind (P x) * avg (fun y => Masks.ind (history H y)) =
      (u * avg (fun y => Masks.ind (history H y))) * Masks.ind (P x) := by ring
  simp_rw [e,avgTimes]
  ring

def routeBill {A L : Type} (s : Finset A) (q : A → RouteQuote (Fin n) L) : Bill n :=
  fun x y => ∑ a ∈ s, (q a x.1 (fun i => (y i).1)).price

theorem trace_on_tickets {A L : Type} (s : Finset A) (q : A → RouteQuote (Fin n) L) :
    traceTotal s q = avg (fun x => avg (routeBill s q x)) := by
  let _ : Nonempty Paths.Vector11 := ⟨fun i => ⟨0,(Paths.limits i.val).1⟩⟩
  have h := joint_split (I:=Fin n) (fun r u _ _ => ∑ a ∈ s, (q a r u).price)
  simp only [avgConst] at h
  exact h.symm

variable (k : Fin 3)

def fixedOwner (o : Fin (Event.width k)) : Ticket :=
  ((⟨o.val,o.isLt.trans_le (Event.limits k).2⟩,0),0)

theorem fixed_eq (o : Fin (Event.width k)) : Event.owner k (fixedOwner k o) = o :=
  Fin.ext (Nat.mod_eq_of_lt o.isLt)

def parentEvent (o : Fin (Event.width k)) (x : Ticket) := Event.owner k x = o

theorem sum_boxes (B : Bill n) :
    avg (fun x => avg (B x)) =
      ∑ o, ∑ S ∈ (univ : Finset (Fin n)).powerset,
        chargeOn B (parentEvent k o) (ownerLane k (fixedOwner k o) S) := by
  unfold chargeOn
  simp_rw [←ownerExact]
  simp_rw [←avgFinset]
  apply congrArg avg
  funext x
  apply congrArg avg
  funext y
  symm
  rw [sum_eq_single_of_mem (Event.owner k x) (mem_univ _)]
  · let z := fixedOwner k (Event.owner k x)
    rw [sum_eq_single_of_mem (matchSet k z y) (mem_powerset.mpr (subset_univ _))]
    · exact if_pos ⟨rfl,rfl⟩
    · intro S _ h
      exact if_neg fun e => h e.2.symm
  · intro o _ h
    exact sum_eq_zero fun S _ => if_neg fun e => h e.1.symm

theorem box_root (B : Bill n) (j : ℕ) (f : State → ℚ)
    (h : ∀ o (S : Finset (Fin n)),
      chargeOn B (parentEvent k o) (ownerLane k (fixedOwner k o) S) ≤
      weight (parentEvent k o) (ownerLane k (fixedOwner k o) S) * f (startState S.card)) :
    avg (fun x => avg (B x)) ≤ root ⟨Event.width k,n,j⟩ f := by
  rw [sum_boxes k]
  refine le_trans (sum_le_sum fun o _ => sum_le_sum fun S _ => h o S) ?_
  have each (o : Fin (Event.width k)) :
      ∑ S ∈ (univ : Finset (Fin n)).powerset,
        weight (parentEvent k o) (ownerLane k (fixedOwner k o) S) * f (startState S.card) =
        (1/(Event.width k:ℚ)) * root ⟨Event.width k,n,j⟩ f := by
    have p : probability (parentEvent k o) = 1/(Event.width k:ℚ) := by
      change probability (fun y => Event.owner k y = o) = _
      simpa only [fixed_eq] using ownerProb k (fixedOwner k o)
    rw [←root_eq (n:=n) k (fixedOwner k o),mul_sum]
    apply sum_congr rfl
    intro S _
    rw [weight,p,ownerExact,mul_assoc]
  simp only [each,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have pos := (Event.limits k).1
  apply le_of_eq
  field_simp

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixTree
/-! Propagate a weighted cover of route histories through the recurrence.
Labels can branch and overlap. Conditions on each node are products of a
target event and one helper event per lane. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 1000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Prefix.Exact

structure Node (n : ℕ) where
  targetEvent : Ticket → Prop
  lanes : Conditions n
  bill : Bill n
  state : State
  factor : ℚ

def Node.charge (u : Node n) := chargeOn u.bill u.targetEvent u.lanes
def Node.cap (u : Node n) (f : State → ℚ) :=
  weight u.targetEvent u.lanes * (u.factor * f u.state)

def Node.cut (u : Node n) : Bill n := fun x y =>
  if u.targetEvent x ∧ history u.lanes y then u.bill x y else 0

theorem Node.leaves (u : Node n) (f : State → ℚ)
    (h : ∀ x y, u.targetEvent x → history u.lanes y → u.bill x y ≤ u.factor * f u.state) :
    u.charge ≤ u.cap f := by
  unfold Node.charge Node.cap
  rw [←constantCharge]
  unfold chargeOn
  apply avgMono
  intro x
  apply avgMono
  intro y
  split
  · rename_i m
    exact h x y m.1 m.2
  · exact le_rfl

private theorem avg_list {A X : Type} [Fintype X] (l : List A) (f : A → X → ℚ) :
    avg (fun x => (l.map fun a => f a x).sum) = (l.map fun a => avg (f a)).sum := by
  induction l with
  | nil => simp [avg]
  | cons v l ih =>
    simp only [List.map_cons,List.sum_cons]
    unfold avg at *
    rw [sum_add_distrib,add_div,ih]

/-- A list preserves multiplicities if the same child occurs more than once. -/
theorem child_list (u : Node n) (l : List (Node n))
    (cover : ∀ x y, u.cut x y ≤ (l.map fun v => v.cut x y).sum) :
    u.charge ≤ (l.map Node.charge).sum := by
  have eq : avg (fun x => avg (fun y => (l.map fun v => v.cut x y).sum)) =
      (l.map Node.charge).sum := by
    simp_rw [avg_list]
    rfl
  rw [←eq]
  unfold Node.charge chargeOn
  apply avgMono
  exact fun x => avgMono (cover x)


def rootNode (k : Fin 3) (B : Bill n) (o : Fin (Event.width k)) (S : Finset (Fin n)) :
    Node n :=
  ⟨parentEvent k o,ownerLane k (fixedOwner k o) S,B,startState S.card,1⟩

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixFrame
/-! Charge a node only for completions agreeing with its trace prefix.
A local witness for each positive completion suffices for a list cover. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
abbrev Tariff (n j : ℕ) := Trace n j → Bill n

structure Frame (n j : ℕ) where
  prefixTrace : Trace n j
  P : Ticket → Prop
  H : Conditions n
  state : State
  factor : ℚ

namespace Frame
variable (q : Tariff n j) (t : ℕ) (u : Frame n j)

def node : Node n :=
  ⟨u.P,u.H,fun x y => slice t u.prefixTrace (fun b => q b x y),u.state,u.factor⟩

def holds (t : ℕ) (u : Frame n j) (x : Ticket) (y : Fin n → Ticket) (b : Trace n j) :=
  u.P x ∧ history u.H y ∧ agrees t u.prefixTrace b

theorem cut_eq (x : Ticket) (y : Fin n → Ticket) :
    (node q t u).cut x y = ∑ b, if holds t u x y b then q b x y else 0 := by
  by_cases p : u.P x
  · by_cases h : history u.H y <;> simp [Node.cut,node,holds,p,h,slice]
  · simp [Node.cut,node,holds,p]

theorem cover (l : List (Frame n j)) (nn : ∀ b x y, 0 ≤ q b x y)
    (hit : ∀ x y b, 0 < q b x y → holds t u x y b →
      ∃ v ∈ l, holds (t+1) v x y b) :
    (node q t u).charge ≤ ((l.map (node q (t+1))).map Node.charge).sum := by
  apply child_list
  intro x y
  rw [List.map_map]
  simp only [Function.comp_def,cut_eq]
  exact branch_cover l (holds t u x y) (fun v => holds (t+1) v x y)
    (fun b => q b x y) (fun b => nn b x y) (hit x y)

theorem finish (f : State → ℚ)
    (last : ∀ x y, u.P x → history u.H y → q u.prefixTrace x y ≤ u.factor * f u.state) :
    (node q (j+1) u).charge ≤ (node q (j+1) u).cap f := by
  apply Node.leaves
  intro x y p h
  simp only [node,slice_done (Nat.le_succ j)]
  exact last x y p h

def first (k : Fin 3) (o : Fin (Event.width k)) (S : Finset (Fin n)) : Frame n j :=
  ⟨fun _ => none,parentEvent k o,ownerLane k (fixedOwner k o) S,startState S.card,1⟩

theorem first_node (k : Fin 3) (o : Fin (Event.width k)) (S : Finset (Fin n)) :
    node q 0 (first k o S) = rootNode k (fun x y => ∑ b, q b x y) o S := by
  simp only [node,first,slice_root,rootNode]

end Frame
end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixPropagate
/-! A local cover and a one-step inequality on every nonnegative
continuation suffice for the complete rational recurrence. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
structure RouteLaw (price : Price) (r : Row) (a h m : ℕ) (C : Type) (charge : C → ℚ) (cap : C → (State → ℚ) → ℚ) where
  valid : ℕ → C → Prop
  finish : ∀ u, valid (r.last+1) u → charge u ≤ cap u (terminal r a h m)
  split : ∀ t ≤ r.last, ∀ u, valid t u → ∃ l : List (C),
    (∀ v ∈ l, valid (t+1) v) ∧
    charge u ≤ (l.map charge).sum ∧
    ∀ f : State → ℚ, (∀ z, 0 ≤ f z) →
      (l.map fun v => cap v f).sum ≤ cap u (step price r t f)

variable {C : Type} {charge : C → ℚ} {cap : C → (State → ℚ) → ℚ}
variable {price : Price} {r : Row} {a h m : ℕ}

theorem RouteLaw.propagate (L : RouteLaw price r a h m C charge cap)
    (F : ℕ → State → ℚ) (nn : ∀ t z, 0 ≤ F t z)
    (endAt : F (r.last+1) = terminal r a h m)
    (next : ∀ t ≤ r.last, F t = step price r t (F (t+1)))
    {t : ℕ} (ht : t ≤ r.last+1) (u : C) (valid : L.valid t u) :
    charge u ≤ cap u (F t) := by
  induction ht using Nat.decreasingInduction generalizing u with
  | self =>
    rw [endAt]
    exact L.finish u valid
  | of_succ t le ih =>
    have lt : t ≤ r.last := by omega
    obtain ⟨l,good,cover,budget⟩ := L.split t lt u valid
    have sum : (l.map charge).sum ≤ (l.map fun v => cap v (F (t+1))).sum := by
      apply List.sum_le_sum
      intro v hv
      exact ih v (good v hv)
    rw [next t lt]
    exact cover.trans (sum.trans (budget (F (t+1)) (nn _)))

theorem RouteLaw.bound (L : RouteLaw price r a h m C charge cap) {t : ℕ} (ht : t ≤ r.last+1)
    (u : C) (valid : L.valid t u) : charge u ≤ cap u (future price r a h m t) :=
  L.propagate (future price r a h m) (fun t => back_nn price r a h m (r.last+1-t))
    (by rw [future,Nat.sub_self,back]) (fun _ => future_step price r a h m) ht u valid

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixIntegral
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Prefix.Exact
variable {price : Price} {a h m : ℕ}

theorem RouteLaw.integral (k : Fin 3) (j : ℕ)
    (L : RouteLaw price ⟨Event.width k,n,j⟩ a h m (Node n) Node.charge Node.cap) (B : Bill n)
    (init : ∀ o S, L.valid 0 (rootNode k B o S)) :
    avg (fun x => avg (B x)) ≤ (numerator price ⟨Event.width k,n,j⟩ a h m : ℚ) / 2^256 := by
  let row : Row := ⟨Event.width k,n,j⟩
  refine le_trans (box_root k B j (future price row a h m 0) ?_)
    (backward price row a h m (Event.limits k).1)
  intro o S
  simpa only [Node.charge,Node.cap,rootNode,one_mul] using
    L.bound (Nat.zero_le _) _ (init o S)

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixInduction
/-! Induction on the number of dates remaining. Only completions
with a positive tariff need a witness for the next step. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
namespace Frame
variable {price : Price} {a h m : ℕ}

def allowance (u : Frame n j) (f : State → ℚ) := weight u.P u.H * (u.factor * f u.state)

structure Proof (k : Fin 3) (price : Price) (a h m : ℕ) (q : Tariff n j) where
  valid : ℕ → Frame n j → Prop
  nn : ∀ b x y, 0 ≤ q b x y
  start : ∀ o S, valid 0 (first k o S)
  done : ∀ u, valid (j+1) u → ∀ x y, u.P x → history u.H y →
    q u.prefixTrace x y ≤ u.factor * terminal ⟨Event.width k,n,j⟩ a h m u.state
  next : ∀ t ≤ j, ∀ u, valid t u → ∃ l : List (Frame n j),
    (∀ v ∈ l, valid (t+1) v) ∧
    (∀ x y b, 0 < q b x y → holds t u x y b → ∃ v ∈ l, holds (t+1) v x y b) ∧
    ∀ f : State → ℚ, (∀ z, 0 ≤ f z) →
      (l.map fun v => allowance v f).sum ≤
        allowance u (step price ⟨Event.width k,n,j⟩ t f)

variable {q : Tariff n j}

def Proof.law (p : Proof k price a h m q) :
    RouteLaw price ⟨Event.width k,n,j⟩ a h m (Node n) Node.charge Node.cap where
  valid t v := ∃ u, p.valid t u ∧ node q t u = v
  finish := by
    rintro _ ⟨u,h,rfl⟩
    exact finish q u _ (p.done u h)
  split := by
    rintro t ht _ ⟨u,h,rfl⟩
    obtain ⟨l,ok,hit,cost⟩ := p.next t ht u h
    refine ⟨l.map (node q (t+1)),?_,cover q t u l p.nn hit,?_⟩
    · intro v hv
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      exact ⟨w,ok w hw,rfl⟩
    · intro f nn
      rw [List.map_map]
      exact cost f nn

theorem Proof.bound (p : Proof k price a h m q) :
    avg (fun x => avg (fun y => ∑ b, q b x y)) ≤
      (numerator price ⟨Event.width k,n,j⟩ a h m : ℚ) / 2^256 := by
  apply RouteLaw.integral k j p.law
  exact fun o S => ⟨first k o S,p.start o S,first_node q k o S⟩

end Frame
end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixModeBudget
/-! Isolate the conditional budget after thinning and resolving any
pending pair. A terminal step has no fresh activations. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact

def idleMove (s : State) (next : ℕ) (test : Check) :=
  Move.mk next false 0 s.pending test 1 0 false

def idleCheck (r : Row) (t : ℕ) (s : State) (i mode : ℕ) :=
  if t == r.last || (!(s.pending && mode == 0) && i == s.center) then Check.old else .skip

def budget (r : Row) (t : ℕ) (s : State) (i mode : ℕ) (F : Move → ℚ) :=
  let next := i + (mode == 2).toNat
  let idle := if t == r.last || (s.pending && mode == 0) || s.center != 0 then
    F (idleMove s next (idleCheck r t s i mode)) else 0
  if t == r.last then idle else idle + sumTwo fun a => activation r t s i next a F

def scaleMode (r : Row) (t : ℕ) (s : State) (mode : ℕ) :=
  if s.pending then
    if s.pending && mode == 0 then (if rebate r t s then 3 else 12)
    else (if rebate r t s then 1 else 3)
  else 4

variable (s : State) (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (m : Marks)

theorem idle_sum (next w : ℕ) (test : Check) :
    normSum s price r t f m [Move.mk next false 0 s.pending test w (s.center+2) false] =
      (w:ℚ)/4 * resume price r t f s m (idleMove s next test) := by
  simp only [normSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    normalize_reward,←mul_assoc]
  rw [norm_idle]
  rfl

theorem moves_sum (i mode : ℕ) :
    normSum s price r t f m (moves r t s i 1 mode) =
      (scaleMode r t s mode : ℚ)/4 * budget r t s i mode (resume price r t f s m) := by
  have scale (q : ℚ) (g : Bool → ℚ) : q * sumTwo g = sumTwo (fun c => q * g c) :=
    mul_add _ _ _
  unfold moves budget scaleMode idleCheck
  dsimp only
  rw [Nat.one_mul]
  generalize (if s.pending then _ else 4) = w
  generalize (if t == r.last || (!(s.pending && mode == 0) && i == s.center) then
    Check.old else Check.skip) = test
  by_cases last : (t == r.last) = true
  · rw [if_pos last,if_pos last]
    simp only [last,Bool.true_or,if_true]
    exact idle_sum _ _ _ _ _ _ _ _ _
  · rw [if_neg last,if_neg last,norm_append,mul_add ((w:ℚ)/4)]
    congr 1
    · split
      · exact idle_sum _ _ _ _ _ _ _ _ _
      · simp
    · rw [norm_two,scale]
      exact congrArg sumTwo (funext fun a => activate_sum _ _ _ _ _ _ _ _ _ a)

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixDraw
/-! The target chooses a bit every time. Pending helpers supply two
additional bits on precisely those dates where a pair is due. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open PairPrice

structure Draw where
  c : Bool
  d : Bool
  e : Bool

def draws (pending : Bool) : List Draw :=
  if pending then [false,true].flatMap fun c => [false,true].flatMap fun d =>
    [false,true].map (Draw.mk c d)
  else [⟨false,false,false⟩,⟨true,false,false⟩]

def Draw.mode (pending a : Bool) (b : Draw) :=
  if pending then pairMode a b.c b.d else 0

def Draw.charge (pending discount a : Bool) (b : Draw) :=
  if pending then PairPrice.charge discount a b.c b.d b.e else 1

def Draw.weight (pending discount a : Bool) (b : Draw) : ℚ :=
  (b.charge pending discount a : ℚ) / (if pending then 8 else 2)

theorem draw_mem (pending : Bool) (b : Draw)
    (off : pending = false → b.d = false ∧ b.e = false) : b ∈ draws pending := by
  obtain ⟨c,d,e⟩ := b
  cases pending
  · obtain ⟨rfl,rfl⟩ : d = false ∧ e = false := off rfl
    cases c <;> simp [draws]
  · simp only [draws,if_true]
    refine List.mem_flatMap.mpr ⟨c,by cases c <;> simp,?_⟩
    refine List.mem_flatMap.mpr ⟨d,by cases d <;> simp,?_⟩
    exact List.mem_map.mpr ⟨e,by cases e <;> simp,rfl⟩

theorem draw_weight (pending discount a : Bool) (b : Draw) :
    0 ≤ b.weight pending discount a := by
  unfold Draw.weight
  split <;> positivity

theorem draw_sum (pending discount a : Bool) (f : ℕ → ℚ) :
    ((draws pending).map fun b => b.weight pending discount a * f (b.mode pending a)).sum =
      ((List.range (if pending then 3 else 1)).map fun m =>
        (modeWeight pending discount m : ℚ)/4 * f m).sum := by
  cases pending
  · norm_num [draws,Draw.weight,Draw.mode,Draw.charge,modeWeight,
      show List.range 1 = [0] by decide]
    <;> ring
  · rw [show (if true then 3 else 1 : ℕ) = 3 from rfl,←pair_average a]
    simp only [draws,if_true,sum_bind,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,Draw.weight,Draw.mode,Draw.charge,sumBits,add_div,div_mul_eq_mul_div]

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixDrawFold
/-! Once a survivor set is fixed, expose the target bit and the
pending helpers before choosing any fresh lanes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact

variable (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
  (m : Marks) (i : ℕ) (a : Bool)

theorem draw_budget :
    ((draws s.pending).map fun b => b.weight s.pending (rebate r t s) a *
      budget r t s i (b.mode s.pending a) (resume price r t f s m)).sum =
    (2:ℚ)^s.center * ((List.range (if s.pending then 3 else 1)).map fun mode =>
      ((moves r t s i 1 mode).map (reward price r t f s m)).sum).sum := by
  have eq (mode : ℕ) : scaleMode r t s mode = modeWeight s.pending (rebate r t s) mode := by
    cases e : s.pending <;> simp [scaleMode,modeWeight,e]
  have h := draw_sum s.pending (rebate r t s) a
    (fun mode => budget r t s i mode (resume price r t f s m))
  rw [h,mul_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro mode _
  rw [Function.comp_apply,←eq]
  exact (moves_sum s price r t f m i mode).symm

def legalDraws (r : Row) (t : ℕ) (s : State) (i : ℕ) :=
  if t == r.last && i != s.center then [] else draws s.pending

theorem draw_fold (split : Marks) (d : ℕ) (size : d + split.active.length = i) :
    let all := {split with retired := split.retired ++ s.marks.retired}
    ((legalDraws r t s i).map fun b => b.weight s.pending (rebate r t s) a *
      budget r t s i (b.mode s.pending a) (resume price r t f s all)).sum =
    (2:ℚ)^s.center * afterThin price r t f s split d := by
  unfold afterThin legalDraws
  dsimp only
  rw [size]
  split
  · simp
  · exact draw_budget _ _ _ _ _ _ _ _

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixMarked
/-! The thinning sum used in the executable recurrence, obtained from
fresh ticket bits. The list of marked identities may be ordered by mask
without any assumption that their masks are distinct. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Prefix.Exact
variable {t : ℕ}

theorem marked_length {I : Type} [DecidableEq I] (mask : I → ℕ)
    (T : Finset I) (l : List I) (hl : l.Nodup) :
    (partitionMarks mask T l).active.length = (l.toFinset ∩ T).card := by
  induction l with
  | nil => simp [partitionMarks]
  | cons i l ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp hl
    rw [partitionMarks,List.toFinset_cons]
    by_cases h : i ∈ T
    · have he : insert i l.toFinset ∩ T = insert i (l.toFinset ∩ T) := by
        ext x
        by_cases e : x = i <;> simp [e,h]
      rw [if_pos h,he,card_insert_of_notMem (by simp [no])]
      exact congrArg Nat.succ (ih nd)
    · have he : insert i l.toFinset ∩ T = l.toFinset ∩ T := by
        ext x
        by_cases e : x = i <;> simp [e,h]
      rw [if_neg h,he]
      exact ih nd

theorem marked_thinning (H : Fin n → Ticket → Prop) (K : Finset (Fin n))
    (hi : t < 46) (ready : ∀ i ∈ K, Exposed k t (H i))
    (c : Bool) (l : List (Fin n)) (hl : l.Nodup) (sub : l.toFinset ⊆ K)
    (mask : Fin n → ℕ) (f : Marks → ℕ → ℚ) :
    ∑ S ∈ K.powerset, probability (history (prescribe H K t (thinBits c S))) *
        f (partitionMarks mask (S ∩ l.toFinset) l) (S \ l.toFinset).card =
      probability (history H) * (1/2)^K.card *
        ((splitMarks (l.map mask)).map fun m =>
          ((List.range (K.card-l.length+1)).map fun a =>
            (choose (K.card-l.length) a : ℚ) * f m a).sum).sum := by
  rw [thin_exact H K hi ready c l.toFinset sub (fun T => f (partitionMarks mask T l)),
    split_sum mask l hl,List.toFinset_card_of_nodup hl]
  apply congrArg (probability (history H) * (1/2)^K.card * ·)
  apply sum_congr rfl
  intro T _
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  simp only [choose_eq]

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixPhysical
/-! Undo the binomial grouping and the thinning denominator. This
identity holds for either target bit, before averaging pending lanes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {t : ℕ}

def remaining (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (m : Marks) (a : ℕ) :=
  (2:ℚ)^s.center * afterThin price r t f s m a

theorem physical_step (price : Price) (r : Row) (f : State → ℚ) (source s : State)
    (eq : source.reset r t = s)
    (H : Fin n → Ticket → Prop) (K : Finset (Fin n))
    (hi : t < 46) (ready : ∀ i ∈ K, Exposed k t (H i))
    (c : Bool) (l : List (Fin n)) (hl : l.Nodup) (sub : l.toFinset ⊆ K)
    (mask : Fin n → ℕ) (marks : s.marks.active = l.map mask) (size : s.center = K.card) :
    ∑ S ∈ K.powerset, probability (history (prescribe H K t (thinBits c S))) *
        remaining price r t f s (partitionMarks mask (S ∩ l.toFinset) l) (S \ l.toFinset).card =
      probability (history H) * step price r t f source := by
  unfold remaining
  have h := marked_thinning H K hi ready c l hl sub mask (afterThin price r t f s)
  rw [step_nested price r t f s source eq, marks, List.length_map,size]
  simp_rw [show ∀ x y : ℚ, x * (2^K.card * y) = 2^K.card * (x*y)
    from fun x y => mul_left_comm _ _ _]
  rw [←mul_sum,h,←mul_assoc, mul_left_comm ((2:ℚ)^K.card), ←mul_pow,
    show (2:ℚ)*(1/2) = 1 by norm_num,one_pow,mul_one]

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixPlans
/-! An explicit list of physical choices for one date. Place the
inner helper first, then remove it before selecting the outer helper. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset
noncomputable section
variable {n : ℕ}

inductive Plan (n : ℕ) where
  | idle
  | direct (fresh : Bool) (lane : Fin n) (visit far : Bool)
  | pair (first second : Bool) (inner outer : Fin n)

def directs (a : Bool) (i : Fin n) : List (Plan n) :=
  [.direct a i true false,.direct a i true true,.direct a i false true,.direct a i false false]

def pairs (P : Bool → Finset (Fin n)) (a c : Bool) :=
  (P a).toList.flatMap fun i => ((P c).erase i).toList.map (Plan.pair a c i)

variable (r : Row) (t : ℕ) (s : State) (m mode : ℕ)


def additions (P : Bool → Finset (Fin n)) (a : Bool) : List (Plan n) :=
  if s.slots r a = 0 then [] else
  (if enabled r t a 9 then (P a).toList.flatMap (directs a) else []) ++
  if m == s.center && enabled r t a 8 then
    [false,true].flatMap fun c =>
      if enabled r t c 8 && restCount r s a c > 0 then pairs P a c else []
  else []

def idleOK := t == r.last || (s.pending && mode == 0) || s.center != 0

def plans (P : Bool → Finset (Fin n)) : List (Plan n) :=
  let rest := if idleOK r t s mode then [Plan.idle] else []
  if t == r.last then rest else rest ++ [false,true].flatMap (additions r t s m P)

def Plan.move (p : Plan n) : Move :=
  let next := m + (mode == 2).toNat
  match p with
  | .idle => idleMove s next (idleCheck r t s m mode)
  | .direct a _ true _ => visitMove s next a
  | .direct a _ false true => leaveMove next a
  | .direct a _ false false => joinMove s next a
  | .pair a c _ _ => pairMove s next a c

def lanePoint (d : Fin n → ℕ) (date distance : ℕ) (i : Fin n) :=
  point r.width date distance (d i == 0)

def Plan.mass (d : Fin n → ℕ) : Plan n → ℚ
  | .idle => 1
  | .direct _ i visit far =>
      (if far then unitRate (lanePoint r d t 1024 i) else unitRate (lanePoint r d t 2049 i)) / 2 *
        (if !visit && far && !(rebate r t s && !s.pending) then 2 else 1)
  | .pair _ _ i j => unitRate (lanePoint r d (t+1) 1024 i) *
      unitRate (lanePoint r d (t+1) 1023 j)

def Plan.cost (d : Fin n → ℕ) (F : Move → ℚ) (p : Plan n) :=
  Plan.mass r t s d p * F (Plan.move r t s m mode p)

theorem sum_plan {A : Type} (P : Finset A) (f : A → ℚ) :
    (P.toList.map f).sum = ∑ i ∈ P, f i := by
  classical
  rw [←List.sum_toFinset _ (nodup_toList P),toList_toFinset]

theorem sum_units {A : Type} (P : Finset A) (f : A → ℕ) :
    ∑ i ∈ P, unitRate (f i) = unitRate (∑ i ∈ P, f i) := by
  simp only [unitRate,div_eq_mul_inv,←sum_mul,Nat.cast_sum]

theorem plan_nn (d : Fin n → ℕ) (F : Move → ℚ) (nn : ∀ v, 0 ≤ F v) (p : Plan n) :
    0 ≤ Plan.cost r t s m mode d F p := by
  apply mul_nonneg _ (nn _)
  cases p <;> simp only [Plan.mass,unitRate] <;> (try split_ifs) <;> positivity

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixDirectSum
/-! Sum both direction choices at both direct sites over a pool. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset
variable {n : ℕ} (r : Row) (t : ℕ) (s : State) (m mode : ℕ)
variable (d : Fin n → ℕ) (F : Move → ℚ)

private theorem flip_discount (b : Bool) :
    (if !b then (2:ℚ) else 1) = (if b then 1 else 2) := by
  cases b <;> rfl

private theorem sum_direct (P : Finset (Fin n)) (f g : Fin n → ℕ) (b : Bool)
    (u v w : ℚ) (x : ℕ) {y : ℕ} (lo : ∑ i ∈ P, f i ≤ x) (hi : ∑ i ∈ P, g i ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ∑ i ∈ P, ((unitRate (f i)+unitRate (g i))/2*u +
      unitRate (g i)/2*(if b then 1 else 2)*v + unitRate (f i)/2*w) ≤
    (unitRate x+unitRate y)/2*u + unitRate y/2*(if b then 1 else 2)*v + unitRate x/2*w := by
  simp only [div_eq_mul_inv,sum_add_distrib,←sum_mul,sum_units]
  have pos : 0 ≤ (if b then (1:ℚ) else 2) := by split <;> positivity
  unfold unitRate
  gcongr

private theorem quad (x y u v w : ℚ) (b : Bool) (cost : Plan n → ℚ) (a : Bool) (i : Fin n)
    (ha : cost (.direct a i true false) = x / 2 * 1 * u)
    (hc : cost (.direct a i true true) = y / 2 * 1 * u)
    (hd : cost (.direct a i false true) = y / 2 * (if !b then 2 else 1) * v)
    (he : cost (.direct a i false false) = x / 2 * 1 * w) :
    ((directs a i).map cost).sum = (x+y)/2*u + y/2*(if b then 1 else 2)*v + x/2*w := by
  simp only [directs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ha,hc,hd,he,
    flip_discount,mul_one,add_zero,add_div,add_mul,add_assoc]

theorem direct_pool (P : Finset (Fin n)) (a : Bool) (nn : ∀ v, 0 ≤ F v)
    (near far : ℕ) (lo : ∑ i ∈ P, lanePoint r d t 2049 i ≤ near)
    (hi : ∑ i ∈ P, lanePoint r d t 1024 i ≤ far) :
    ((P.toList.flatMap (directs a)).map (Plan.cost r t s m mode d F)).sum ≤
      directSum s (m+(mode == 2).toNat) near far (rebate r t s && !s.pending) a F := by
  let next := m+(mode == 2).toNat
  let discount := rebate r t s && !s.pending
  have eq (i : Fin n) :
      ((directs a i).map (Plan.cost r t s m mode d F)).sum =
        directSum s next (lanePoint r d t 2049 i) (lanePoint r d t 1024 i) discount a F := by
    unfold directSum
    exact quad (unitRate (lanePoint r d t 2049 i)) (unitRate (lanePoint r d t 1024 i))
      (F (visitMove s next a)) (F (leaveMove next a)) (F (joinMove s next a)) discount
      (Plan.cost r t s m mode d F) a i rfl rfl rfl rfl
  rw [sum_bind,sum_plan]
  simp_rw [eq]
  simp only [directSum,next,discount]
  exact sum_direct P (lanePoint r d t 2049) (lanePoint r d t 1024) discount
    (F (visitMove s next a)) (F (leaveMove next a)) (F (joinMove s next a)) near lo hi
    (nn _) (nn _) (nn _)

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixPairSum
/-! Bound the ordered pair sum in integer point units before scaling. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset
variable {n : ℕ} (r : Row) (t : ℕ) (s : State) (m mode : ℕ)
variable (d : Fin n → ℕ) (F : Move → ℚ)

theorem pair_pool (P : Bool → Finset (Fin n)) (a c : Bool) (nn : ∀ v, 0 ≤ F v)
    (inner outer : ℕ) (lo : ∑ i ∈ P a, lanePoint r d (t+1) 1024 i ≤ inner)
    (hi : ∀ i ∈ P a, ∑ j ∈ (P c).erase i, lanePoint r d (t+1) 1023 j ≤ outer) :
    ((pairs P a c).map (Plan.cost r t s m mode d F)).sum ≤
      pairSum s (m+(mode == 2).toNat) inner outer a c F := by
  let val := F (pairMove s (m+(mode == 2).toNat) a c)
  let f := lanePoint r d (t+1) 1024
  let g := lanePoint r d (t+1) 1023
  have eq (i j : Fin n) :
      Plan.cost r t s m mode d F (.pair a c i j) = ↑(f i*g j) * ((1:ℚ)/2^96 * val) := by
    change unitRate (f i) * unitRate (g j) * val = _
    rw [Nat.cast_mul,unitRate,unitRate]
    ring
  rw [pairs,sum_bind,sum_plan]
  simp only [List.map_map,Function.comp_def,sum_plan,eq,←sum_mul,←Nat.cast_sum]
  have le := ordered_pairs (P a) (P c) f g lo hi
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le)
    (mul_nonneg (by positivity) (nn _))) ?_
  change ↑(inner*outer) * ((1:ℚ)/2^96 * val) ≤ unitRate inner * unitRate outer * val
  rw [Nat.cast_mul,unitRate,unitRate]
  exact le_of_eq (by ring)

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixPools
/-! Pay the ordered pair totals from the inventory, even after
removal of the first helper from the second pool. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset
variable {n : ℕ} {r : Row} {t : ℕ} {s : State} {B : Finset (Fin n)} {d : Fin n → ℕ}

def pools (r : Row) (t : ℕ) (B : Finset (Fin n)) (d : Fin n → ℕ) :=
  pool (book (phase r t) B d) B

theorem pool_cross {i : Fin n} {a c : Bool} (mem : i ∈ pools r t B d a) :
    i ∈ pools r t B d c ↔ a = c := by
  cases a <;> cases c <;> simp [pools,pool] at mem ⊢ <;> tauto

theorem rest_size (h : Inventory r t s B d) {a : Bool} (c : Bool) {i : Fin n}
    (mem : i ∈ pools r t B d a) :
    ((pools r t B d c).erase i).card = restCount r s a c := by
  have size : (pools r t B d c).card = s.slots r c := pool_size h c
  unfold restCount
  by_cases e : a = c
  · rw [card_erase_of_mem ((pool_cross mem).mpr e),size,e]
    simp
  · rw [erase_eq_of_notMem (mt (pool_cross mem).mp e),size]
    rw [show (a == c) = false from beq_eq_false_iff_ne.mpr e]; rfl

theorem pool_total (h : Inventory r t s B d) (a : Bool) (date dist : ℕ) :
    ∑ i ∈ pools r t B d a, lanePoint r d date dist i ≤
      s.total r t a date dist (s.slots r a) := by
  rw [←pool_size h]
  exact pool_rates h (Subset.refl _) _ _

theorem pairs_bound (h : Inventory r t s B d) (m mode : ℕ) (a c : Bool)
    (F : Move → ℚ) (nn : ∀ v, 0 ≤ F v) :
    ((pairs (pools r t B d) a c).map (Plan.cost r t s m mode d F)).sum ≤
      pairSum s (m+(mode == 2).toNat) (s.total r t a (t+1) 1024 (s.slots r a))
        (s.total r t c (t+1) 1023 (restCount r s a c)) a c F := by
  apply pair_pool _ _ _ _ _ _ _ _ _ _ nn _ _ (pool_total h a _ _)
  intro i mem
  rw [←rest_size h c mem]
  exact pool_rates h (erase_subset _ _) _ _

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixPlanBound
/-! Sum over the enumerated physical choices for fixed thinning and service. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset
variable {n : ℕ} {r : Row} {t : ℕ} {s : State} {B : Finset (Fin n)} {d : Fin n → ℕ}
variable (h : Inventory r t s B d) (m mode : ℕ) (F : Move → ℚ) (nn : ∀ v, 0 ≤ F v)

private theorem two_bound {A : Type} (l : Bool → List A) (cost : A → ℚ) (f : Bool → ℚ)
    (le : ∀ a, ((l a).map cost).sum ≤ f a) :
    (([false,true].flatMap l).map cost).sum ≤ sumTwo f := by
  rw [sum_bind]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,sumTwo]
  exact add_le_add (le false) (le true)

include h nn

theorem additions_bound (a : Bool) :
    ((additions r t s m (pools r t B d) a).map (Plan.cost r t s m mode d F)).sum ≤
      activation r t s m (m+(mode == 2).toNat) a F := by
  unfold additions activation
  dsimp only
  split
  · simp
  rw [List.map_append,List.sum_append]
  apply add_le_add
  · split
    · exact direct_pool _ _ _ _ _ _ _ _ _ nn _ _ (pool_total h a _ _) (pool_total h a _ _)
    · simp
  split
  · apply two_bound
    intro c
    split
    · exact pairs_bound h m mode a c F nn
    · simp
  · simp

theorem plans_bound :
    ((plans r t s m mode (pools r t B d)).map (Plan.cost r t s m mode d F)).sum ≤
      budget r t s m mode F := by
  have idle :
      ((if idleOK r t s mode then [Plan.idle] else []).map (Plan.cost r t s m mode d F)).sum =
        if idleOK r t s mode then F (idleMove s (m+(mode == 2).toNat) (idleCheck r t s m mode)) else 0 := by
    split <;> simp [Plan.cost,Plan.mass,Plan.move]
  unfold plans budget
  dsimp only
  split
  · exact le_of_eq idle
  rw [List.map_append,List.sum_append]
  exact add_le_add (le_of_eq idle) (two_bound _ _ _ (additions_bound h m mode F nn))

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixOptions
/-! Group one day's choices by survivor set, then by fresh bits.
Each plan pays the rate for its specific lanes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
structure Choice (n : ℕ) where
  keep : Finset (Fin n)
  draw : Draw
  plan : Plan n

variable {r : Row} {t : ℕ} {s : State} {B K : Finset (Fin n)} {d : Fin n → ℕ}
variable (a : Bool)

def optionsAt (r : Row) (t : ℕ) (s : State) (B : Finset (Fin n)) (d : Fin n → ℕ)
    (S : Finset (Fin n)) :=
  (legalDraws r t s S.card).flatMap fun b =>
    (plans r t s S.card (b.mode s.pending a) (pools r t B d)).map (Choice.mk S b)

def physicalChoices (r : Row) (t : ℕ) (s : State) (B : Finset (Fin n)) (d : Fin n → ℕ)
    (K : Finset (Fin n)) := K.powerset.toList.flatMap (optionsAt a r t s B d)

def Choice.cost (r : Row) (t : ℕ) (s : State) (d : Fin n → ℕ)
    (μ : Fin n → ℕ) (l : List (Fin n)) (price : Price) (f : State → ℚ) (u : Choice n) :=
  u.draw.weight s.pending (rebate r t s) a *
    Plan.cost r t s u.keep.card (u.draw.mode s.pending a) d
      (resume price r t f s (splitAt μ u.keep l s.marks)) u.plan

theorem options_bound (inv : Inventory r t s B d) (S : Finset (Fin n))
    (μ : Fin n → ℕ) (l : List (Fin n)) (hl : l.Nodup)
    (price : Price) (f : State → ℚ) (nn : ∀ z, 0 ≤ f z) :
    ((optionsAt a r t s B d S).map (Choice.cost a r t s d μ l price f)).sum ≤
      remaining price r t f s (partitionMarks μ (S ∩ l.toFinset) l) (S \ l.toFinset).card := by
  have size : (S \ l.toFinset).card + (partitionMarks μ (S ∩ l.toFinset) l).active.length =
      S.card := by
    rw [marked_length μ _ _ hl,inter_comm l.toFinset,inter_assoc,inter_self]
    exact card_sdiff_add_card_inter _ _
  rw [remaining,←draw_fold price r t f s S.card a _ _ size,optionsAt,sum_bind]
  apply List.sum_le_sum
  intro b _
  rw [List.map_map]
  let F := resume price r t f s (splitAt μ S l s.marks)
  have pos (v : Move) : 0 ≤ F v := resume_nn _ _ _ _ _ _ _ nn
  have le := plans_bound inv S.card (b.mode s.pending a) F pos
  have paid := mul_le_mul_of_nonneg_left le (draw_weight s.pending (rebate r t s) a b)
  rw [mul_list_sum,List.map_map] at paid
  exact paid

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixChoiceSum
/-! A single comparison for the full list of physical choices.
The thinning denominator can be taken outside the remaining average. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {r : Row} {t : ℕ} {s : State} {B : Finset (Fin n)} {d : Fin n → ℕ}

theorem choices_bound (inv : Inventory r t s B d) (a : Bool)
    (price : Price) (f : State → ℚ) (nn : ∀ z, 0 ≤ f z) (source : State)
    (eq : source.reset r t = s)
    (H : Fin n → Ticket → Prop) (K : Finset (Fin n))
    (hi : t < 46) (ready : ∀ i ∈ K, Exposed k t (H i))
    (l : List (Fin n)) (hl : l.Nodup) (sub : l.toFinset ⊆ K)
    (μ : Fin n → ℕ) (marks : s.marks.active = l.map μ) (size : s.center = K.card) :
    probability (history H) * (1/2)^K.card *
      ((physicalChoices a r t s B d K).map (Choice.cost a r t s d μ l price f)).sum ≤
      probability (history H) * step price r t f source := by
  rw [←physical_step price r f source s eq H K hi ready false l hl sub μ marks size,
    physicalChoices,sum_bind,sum_plan,mul_sum]
  apply sum_le_sum
  intro S _
  rw [prescribe_prob H K hi ready]
  exact mul_le_mul_of_nonneg_left (options_bound a inv S μ l hl price f nn)
    (mul_nonneg (probNN _) (by positivity))

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixMembership
/-! Membership criteria for the enumerated plans. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
open Finset
variable {n : ℕ} {r : Row} {t : ℕ} {s : State} {B : Finset (Fin n)} {d : Fin n → ℕ}
variable {m mode : ℕ} {a c : Bool} {i u : Fin n}

theorem idle_plan (P : Bool → Finset (Fin n)) (ok : idleOK r t s mode = true) :
    Plan.idle ∈ plans r t s m mode P := by
  unfold plans
  simp only [ok,if_true]
  split <;> simp

theorem add_plan {p : Plan n} {P : Bool → Finset (Fin n)} (lt : t < r.last)
    (mem : p ∈ additions r t s m P a) : p ∈ plans r t s m mode P := by
  unfold plans
  rw [if_neg (by simpa using lt.ne)]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,by cases a <;> simp,mem⟩)

theorem slot_ne (h : Inventory r t s B d) (mem : i ∈ pools r t B d a) :
    s.slots r a ≠ 0 := by
  rw [←pool_size h]
  exact (card_pos.mpr ⟨i,mem⟩).ne'

theorem direct_plan (h : Inventory r t s B d) (lt : t < r.last)
    (mem : i ∈ pools r t B d a) (age : enabled r t a 9 = true) (v f : Bool) :
    Plan.direct a i v f ∈ plans r t s m mode (pools r t B d) := by
  apply add_plan (a:=a) lt
  rw [additions,if_neg (slot_ne h mem),if_pos age]
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨i,mem_toList.mpr mem,by cases v <;> cases f <;> simp [directs]⟩

theorem pair_plan (h : Inventory r t s B d) (lt : t < r.last) (stay : m = s.center)
    (mem : i ∈ pools r t B d a) (age : enabled r t a 8 = true)
    (mem' : u ∈ pools r t B d c) (age' : enabled r t c 8 = true) (ne : u ≠ i) :
    Plan.pair a c i u ∈ plans r t s m mode (pools r t B d) := by
  have rest := mem_erase.mpr ⟨ne,mem'⟩
  have pos : 0 < restCount r s a c := by
    rw [←rest_size h c mem]
    exact card_pos.mpr ⟨_,rest⟩
  apply add_plan (a:=a) lt
  rw [additions,if_neg (slot_ne h mem)]
  apply List.mem_append_right
  rw [if_pos (by simp [stay,age])]
  refine List.mem_flatMap.mpr ⟨c,by cases c <;> simp,?_⟩
  rw [if_pos (by simp [age',pos])]
  exact List.mem_flatMap.mpr ⟨i,mem_toList.mpr mem,
    List.mem_map.mpr ⟨u,mem_toList.mpr rest,rfl⟩⟩

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact
end

section -- Uniform2754LateExactPrefixEligible
/-! A new use belongs to the indicated pool and meets its age test. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

def available (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  pools (rowFor k n j) t (busy k x y tr t) (observed k x y tr t)

theorem use_mem (h : Legal k x y tr) (mem : i ∈ newUses tr t) :
    i ∈ available k x y tr t (freshAt k x y tr t i) := by
  have off := Prefix.Exact.Legal.inactive h mem
  change i ∈ pool (counted k x y tr t) (busy k x y tr t) _
  by_cases e : i ∈ counted k x y tr t <;> simp [pool,freshAt,e,off]

def resting (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  ∀ i ∉ busy k x y tr t, ∃ H fee, Dormant k x j H (observed k x y tr t i) fee ∧ H (y i)

theorem enabled_use (z : Core k x y tr t s μ p) (h : Legal k x y tr)
    (rest : resting k x y tr t) (a : ℕ)
    (choice : (i ∈ singles tr t ∧ a = 9) ∨ (i ∈ waiting tr (t+1) ∧ a = 8)) :
    enabled (rowFor k n j) t (freshAt k x y tr t i) a = true := by
  have mem : i ∈ newUses tr t := mem_union.mpr (choice.imp And.left And.left)
  have ok := use_mem h mem
  cases e : freshAt k x y tr t i
  · rw [e] at ok
    have age := booked_age ok
    have pos : 0 < observed k x y tr t i := Nat.zero_le _ |>.trans_lt age
    obtain ⟨H,fee,old,hy⟩ := rest i (Prefix.Exact.Legal.inactive h mem)
    have gap : phase (rowFor k n j) t + a ≤ t := by
      rcases choice with ⟨u,rfl⟩|⟨u,rfl⟩
      · have := Prefix.Exact.Legal.single_age h u old hy (z.counts.time i) pos
        omega
      · have := Prefix.Exact.Legal.pair_age h u old hy (z.counts.time i) pos
        omega
    unfold phase at gap
    simp only [enabled,Bool.false_or,decide_eq_true_eq]
    split at gap <;> split <;> omega
  · rfl

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixIdlePlan
/-! The idle branch records the old cohort exactly on dates where
it must supply a rank test. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

theorem state_pending (h : Legal k x y tr)
    (inv : Inventory (rowFor k n j) t s (busy k x y tr t) (observed k x y tr t))
    (center : s.center = (active k x y tr t).card) :
    s.pending = queued tr t := by
  have e := inv.busy
  rw [State.busy,center,busy_size h] at e
  cases a : s.pending <;> cases b : queued tr t <;> simp [a,b] at e ⊢

theorem idle_logic (h : Legal k x y tr) (le : t ≤ j) (e : atTime tr t = none)
    (center : s.center = (active k x y tr t).card) (pend : s.pending = queued tr t) :
    idleOK (rowFor k n j) t s (modeOf x y tr t) = true ∧
    idleCheck (rowFor k n j) t s (survivors k x y tr t).card (modeOf x y tr t) =
      decision k x y tr t := by
  have freeEq := (mode_spec h t).2.1
  constructor
  · simp [idleOK,rowFor,center,pend,←freeEq]
    by_cases last : t = j
    · simp [last]
    have lt := lt_of_le_of_ne le last
    by_cases f : free x tr t
    · simp [f]
    have hit := h.idle ⟨t,lt⟩ (by simpa [atTime,lt] using e) f
    simp [hit.ne_empty]
  · cases q : queued tr t <;> simp [q,idleCheck,decision,e,rowFor,center,pend,freeEq,survivors_card]

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixSelection
/-! Select a plan from the action and the site of a direct helper. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

def selection (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) : Plan n :=
  let a := freshAt k x y tr t
  let c := Event.turn x t
  match atTime tr t with
  | none => .idle
  | some (.inl (u,v)) => .direct (a u) u v (decide (¬central k x y u t))
  | some (.inr l) => .pair (a (l c)) (a (l (!c))) (l c) (l (!c))

theorem actual_service (h : Legal k x y tr) {v : Bool} (e : atTime tr t = some (.inl (i,v))) :
    let far := decide (¬central k x y i t)
    (Event.path k (y i)).site t = directSite (Event.path k x) t far ∧
    Event.turn (y i) t = serviceBit (Event.turn x t) v far ∧
    gap k x (y i) (t+1) = directLift (Event.turn x t) v far ∧
    (central k x y i (t+1) ↔ v = false ∧ far = false) := by
  unfold atTime at e
  split at e
  · rename_i lt
    obtain ⟨f,site,bit,lift⟩ := serves_pin _ _ _ _ (h.single ⟨t,lt⟩ i v e).2.2
    have eq : decide (¬central k x y i t) = f := by
      change (Event.path k (y i)).site t = directSite (Event.path k x) t f at site
      cases f
      · have hc : central k x y i t := site
        simp [hc]
      · have hc : ¬central k x y i t := by
          unfold central
          rw [site]
          exact (other_spec _ _).1
        simp [hc]
    dsimp only
    rw [eq]
    have small : (directLift (Event.turn x t) v f).natAbs ≤ 4 := by
      rw [direct_size]; split_ifs <;> decide
    refine ⟨site,bit,gap_eq small lift,(centered_lift small lift).trans ?_⟩
    rw [←Int.natAbs_eq_zero,direct_size]
    cases v <;> cases f <;> simp
  · contradiction

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixSelected
/-! Every legal selection is listed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

theorem selected_mem (z : Core k x y tr t s μ p) (h : Legal k x y tr)
    (rest : resting k x y tr t) (le : t ≤ j) :
    let r := rowFor k n j
    selection k x y tr t ∈ plans r t (s.reset r t) (survivors k x y tr t).card
      (modeOf x y tr t) (available k x y tr t) := by
  have inv := z.counts.reset
  have center : (s.reset (rowFor k n j) t).center = (active k x y tr t).card := by
    unfold State.reset; split <;> exact z.center
  have pend := state_pending h inv center
  dsimp only [selection]
  cases e : atTime tr t with
  | none => exact idle_plan _ (idle_logic h le e center pend).1
  | some a =>
    have lt : t < j := by
      by_contra no
      simp [atTime,no] at e
    cases a with
    | inl q =>
      obtain ⟨u,v⟩ := q
      have use := singles_iff.mpr ⟨v,e⟩
      exact direct_plan inv lt (use_mem h (mem_union_left _ use))
        (enabled_use z h rest _ (.inl ⟨use,rfl⟩)) _ _
    | inr l =>
      have choice : tr ⟨t,lt⟩ = some (.inr l) := by simpa [atTime,lt] using e
      have stay := (survivors_card.mpr (h.double ⟨t,lt⟩ l choice).1).trans center.symm
      have use (b : Bool) : l b ∈ waiting tr (t+1) := waiting_iff.mpr ⟨l,b,e,rfl⟩
      have mem (b : Bool) := use_mem h (mem_union_right (singles tr t) (use b))
      have age (b : Bool) := enabled_use z h rest 8 (.inr ⟨use b,rfl⟩)
      apply pair_plan inv lt stay (mem _) (age _) (mem _) (age _)
      intro eq
      have ne := pair_injective h ⟨t,lt⟩ l choice eq
      cases a : Event.turn x t <;> simp [a] at ne

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixSelectedMove
/-! The selected move has exactly the physical descriptor. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

theorem selected_move (h : Legal k x y tr) (le : t ≤ j)
    (center : s.center = (active k x y tr t).card) (pend : s.pending = queued tr t) :
    Plan.move (rowFor k n j) t s (survivors k x y tr t).card (modeOf x y tr t)
      (selection k x y tr t) = physicalMove k x y tr t := by
  cases e : atTime tr t with
  | none =>
    have eq := (idle_logic h le e center pend).2
    simp only [selection,e,Plan.move,physicalMove,paired,addedAt,eq,idleMove,descriptor,pend]
    by_cases test : t = j ∨ (¬free x tr t ∧ stays k x y tr t) <;> simp [decision,e,test,joined]
  | some a =>
    cases a with
    | inl q =>
      obtain ⟨u,v⟩ := q
      have eq := (actual_service h e).2.2.2
      simp only [selection,e,physicalMove,paired,addedAt,descriptor,decision,eq]
      cases v <;> cases f : decide (¬central k x y u t) <;>
        simp [Plan.move,joined,visitMove,leaveMove,joinMove,pend]
    | inr l =>
      simp [selection,e,physicalMove,paired,addedAt,descriptor,decision,Plan.move,joined,pairMove,pend]

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixDue
/-! Recover the pending pair and read the three bits for a choice. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

def due (tr : Trace n j) : ℕ → Option (Bool → Fin n)
  | 0 => none
  | u+1 =>
    match atTime tr u with
    | some (.inr l) => some l
    | _ => none

def previous (x : Ticket) : ℕ → Bool
  | 0 => false
  | t+1 => Event.turn x t

def drawAt (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) : Draw :=
  match due tr t with
  | none => ⟨Event.turn x t,false,false⟩
  | some l =>
    let a := previous x t
    ⟨Event.turn x t, Event.turn (y (l a)) t, Event.turn (y (l (!a))) t⟩

theorem due_queued (tr : Trace n j) (t : ℕ) :
    (due tr t).isSome = queued tr t := by
  cases t with
  | zero => rfl
  | succ u =>
    simp only [due,queued,paired]
    cases atTime tr u with
    | none => rfl
    | some a => cases a <;> rfl

theorem due_iff {l : Bool → Fin n} :
    due tr t = some l ↔ ∃ u : Fin j, t = u.val+1 ∧ tr u = some (.inr l) := by
  constructor
  · cases t with
    | zero => intro h; cases h
    | succ u =>
      rw [due,atTime]
      by_cases lt : u < j
      · rw [dif_pos lt]
        cases h : tr ⟨u,lt⟩ with
        | none => simp
        | some a =>
          cases a with
          | inl => simp
          | inr b =>
            intro e
            have : b = l := Option.some.inj e
            exact ⟨_,rfl,this ▸ h⟩
      · simp [lt]
  · rintro ⟨u,rfl,h⟩
    simp [due,atTime,u.isLt,h]

theorem due_wait :
    i ∈ waiting tr t ↔ ∃ l z, due tr t = some l ∧ l z = i := by
  constructor
  · intro hit
    obtain ⟨u,l,z,time,e,eq⟩ := (mem_filter.mp hit).2
    exact ⟨l,z,due_iff.mpr ⟨u,time.symm,e⟩,eq⟩
  · rintro ⟨l,z,e,eq⟩
    obtain ⟨u,time,h⟩ := due_iff.mp e
    exact mem_filter.mpr ⟨mem_univ _,u,l,z,time.symm,h,eq⟩

theorem actual_draw (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :
    (drawAt x y tr t).c = Event.turn x t ∧
    drawAt x y tr t ∈ draws (queued tr t) ∧
    (drawAt x y tr t).mode (queued tr t) (previous x t) = modeOf x y tr t := by
  refine ⟨by unfold drawAt; split <;> rfl,draw_mem _ _ ?_,?_⟩
  · rw [←due_queued]
    cases e : due tr t <;> simp [drawAt,e]
  · cases t with
    | zero => rfl
    | succ u =>
      simp only [drawAt,due,queued,paired,modeOf,previous]
      cases atTime tr u with
      | none => rfl
      | some a => cases a <;> rfl

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixPicked
/-! Every positive completion determines one physical choice.
Its action and unweighted transition are recoverable from that choice. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

def picked (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) : Choice n :=
  ⟨survivors k x y tr t,drawAt x y tr t,selection k x y tr t⟩

theorem picked_mem (z : Core k x y tr t s μ p) (h : Legal k x y tr)
    (rest : resting k x y tr t) (le : t ≤ j) :
    let r := rowFor k n j
    picked k x y tr t ∈ physicalChoices (previous x t) r t (s.reset r t)
      (busy k x y tr t) (observed k x y tr t) (active k x y tr t) := by
  have center : (s.reset (rowFor k n j) t).center = (active k x y tr t).card := by
    unfold State.reset; split <;> exact z.center
  have pend := state_pending h z.counts.reset center
  obtain ⟨_,mem,mode⟩ := actual_draw x y tr t
  have ok : drawAt x y tr t ∈ legalDraws (rowFor k n j) t (s.reset (rowFor k n j) t)
      (survivors k x y tr t).card := by
    unfold legalDraws
    rw [center,pend,if_neg]
    · exact mem
    · simp only [rowFor,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
      rintro ⟨rfl,no⟩
      exact no (survivors_card.mpr h.last)
  refine List.mem_flatMap.mpr ⟨survivors k x y tr t,mem_toList.mpr
    (mem_powerset.mpr (filter_subset _ _)),?_⟩
  refine List.mem_flatMap.mpr ⟨_,ok,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
  rw [pend,mode]
  exact selected_mem z h rest le

def Plan.action (c : Bool) : Plan n → Option (Action n)
  | .idle => none
  | .direct _ u v _ => some (.inl (u,v))
  | .pair _ _ u w => some (.inr fun z => if z = c then u else w)

theorem selected_action (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :
    (selection k x y tr t).action (Event.turn x t) = atTime tr t := by
  unfold selection
  cases atTime tr t with
  | none => rfl
  | some a =>
    cases a with
    | inl uv => cases uv; rfl
    | inr l =>
      have eq (c : Bool) : (fun z => if z = c then l c else l (!c)) = l := by
        funext z
        cases z <;> cases c <;> rfl
      simp only [Plan.action,eq]

def Choice.move (r : Row) (t : ℕ) (s : State) (a : Bool) (u : Choice n) :=
  u.plan.move r t s u.keep.card (u.draw.mode s.pending a)

theorem picked_move (h : Legal k x y tr) (le : t ≤ j)
    (center : s.center = (active k x y tr t).card) (pend : s.pending = queued tr t) :
    (picked k x y tr t).move (rowFor k n j) t s (previous x t) = physicalMove k x y tr t := by
  simp only [Choice.move,picked,pend,(actual_draw x y tr t).2.2]
  exact selected_move h le center pend

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixDiscountOff
/-! Previously discounted lanes are disjoint from this date's
observations. Only a new discount affects the current release product. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {D : Finset (Fin n)} {i : Fin n}

theorem Discounts.off (h : Discounts k x y tr t D) (le : t ≤ j) (mem : i ∈ D) :
    i ∉ touched k x y tr t := by
  obtain ⟨u,lt,_,_,_,eq,_⟩ := h.dates i mem
  intro hit
  have bound : t+1 ≤ observed k x y tr (j+1) i :=
    (lastObs_bound _ _ _).2.2 _ (Nat.succ_le_succ le) (mem_touched.mp hit)
  omega

theorem Discounts.fresh (h : Discounts k x y tr t D) (le : t ≤ j)
    (A : Finset (Fin n)) (hit : i ∈ touched k x y tr t) :
    releaseCost k x y t (D ∪ A) i = releaseCost k x y t A i := by
  have off : i ∉ D := fun e => h.off le e hit
  simp [releaseCost,off]

theorem Discounts.account (h : Discounts k x y tr t D) (legal : Legal k x y tr)
    (le : t ≤ j) {A : Finset (Fin n)} (new : A ⊆ touched k x y tr t) :
    (∏ i, (owed k x y tr (t+1) (D ∪ A) i : ℚ)) *
      (∏ i ∈ newUses tr t, (owed k x y tr t D i : ℚ)) =
    (∏ i, (owed k x y tr t D i : ℚ)) *
      ∏ i ∈ touched k x y tr t, (releaseCost k x y t A i : ℚ) := by
  have eq : ∀ i ∉ touched k x y tr t, i ∈ D ∪ A ↔ i ∈ D := by
    intro i off
    rw [mem_union,or_iff_left (fun e => off (new e))]
  rw [Prefix.Exact.account legal eq]
  exact congrArg (_ * ·) (prod_congr rfl fun i hi => congrArg Nat.cast (h.fresh le A hi))

theorem active_unit (A : Finset (Fin n)) (hit : i ∈ active k x y tr t) :
    releaseCost k x y t A i = 1 := by
  have b (u v : Bool) : ((u.toNat : ℤ) - v.toNat).natAbs = 1 ∨ (u.toNat : ℤ) - v.toNat = 0 := by
    revert u v; decide +kernel
  unfold releaseCost
  rw [active_gap hit]
  rcases b (Event.turn (y i) t) (Event.turn x t) with e|e
  · simp [priorFee,e]
  · simp [e]

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixWaive
/-! Reserve the rebate for the outer pending lane when a pair is
due. A direct alternate departure can use it on an unpaired date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

variable {D : Finset (Fin n)}

def Plan.alternate : Plan n → Finset (Fin n)
  | .direct _ u false true => {u}
  | _ => ∅

def waive (discount a : Bool) (pending : Option (Bool → Fin n)) (plan : Plan n) :=
  if discount then
    match pending with
    | some l => {l (!a)}
    | none => plan.alternate
  else ∅

def waived (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j)
    (t : ℕ) (discount : Bool) :=
  waive discount (previous x t) (due tr t) (selection k x y tr t)

theorem outer_hit (h : Legal k x y tr) {l : Bool → Fin n} (e : due tr t = some l) :
    let u := l (!(previous x t))
    u ∈ touched k x y tr t ∧ 2 ≤ (gap k x (y u) (t+1)).natAbs := by
  obtain ⟨v,rfl,eq⟩ := due_iff.mp e
  refine ⟨mem_union_left _ (mem_union_right _ (due_wait.mpr ⟨l,_,e,rfl⟩)),?_⟩
  rw [pair_gap h eq]
  exact (PairPrice.offsets _ _ true _).2.2.1

theorem alternate_hit (h : Legal k x y tr)
    (m : i ∈ (selection k x y tr t).alternate) :
    i ∈ touched k x y tr t ∧ 2 ≤ (gap k x (y i) (t+1)).natAbs := by
  unfold selection at m
  cases e : atTime tr t with
  | none => simp [e,Plan.alternate] at m
  | some a =>
    cases a with
    | inr l => simp [e,Plan.alternate] at m
    | inl q =>
      obtain ⟨u,v⟩ := q
      cases v
      · have lift := (actual_service h e).2.2.1
        cases f : decide (¬central k x y u t) <;> simp [e,f,Plan.alternate] at m
        subst i
        refine ⟨mem_union_right _ (singles_iff.mpr ⟨_,e⟩),?_⟩
        rw [lift,direct_size,f]
        decide
      · simp [e,Plan.alternate] at m

theorem waived_spec (h : Legal k x y tr) (b : Bool)
    (m : i ∈ waived k x y tr t b) :
    b = true ∧ i ∈ touched k x y tr t ∧ 2 ≤ (gap k x (y i) (t+1)).natAbs := by
  cases b
  · simp [waived,waive] at m
  refine ⟨rfl,?_⟩
  cases e : due tr t with
  | none => exact alternate_hit h (by simpa [waived,waive,e] using m)
  | some l =>
    have eq : i = l (!(previous x t)) := by simpa [waived,waive,e] using m
    subst i
    exact outer_hit h e

theorem waived_size (b a : Bool) (pending : Option (Bool → Fin n)) (plan : Plan n) :
    waive b a pending plan = ∅ ∨ ∃ u, waive b a pending plan = {u} := by
  cases b
  · exact Or.inl rfl
  cases pending with
  | some l => exact Or.inr ⟨_,rfl⟩
  | none =>
    cases plan with
    | idle => exact Or.inl rfl
    | pair => exact Or.inl rfl
    | direct f u v w =>
      cases v <;> cases w <;> first | exact Or.inl rfl | exact Or.inr ⟨u,rfl⟩

theorem Discounts.next (d : Discounts k x y tr t D) (legal : Legal k x y tr)
    (st : Recorded k x y tr t s) (le : t ≤ j) :
    Discounts k x y tr (t+1) (D ∪ waived k x y tr t (rebate (rowFor k n j) t s)) := by
  let b := rebate (rowFor k n j) t s
  let A := waived k x y tr t b
  have size : A = ∅ ∨ ∃ u, A = {u} := waived_size _ _ _ _
  change Discounts k x y tr (t+1) (D ∪ A)
  rcases size with e|⟨u,e⟩
  · rw [e,union_empty]; exact d.skip
  have m : u ∈ A := by rw [e]; simp
  obtain ⟨paid,hit,big⟩ := waived_spec legal b m
  rw [e,union_comm,singleton_union]
  exact d.add legal st le paid hit big

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixSample
/-! At a node the positive completions share a count, a rank
register, and an account for dormant lanes. Only sites needed for
the next exposure are required to be fixed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
structure Sample (n j : ℕ) where
  x : Ticket
  y : Fin n → Ticket
  tr : Trace n j

def Sample.hit (q : Tariff n j) (t : ℕ) (u : Frame n j) (w : Sample n j) :=
  0 < q w.tr w.x w.y ∧ Frame.holds t u w.x w.y w.tr

def Sample.pick (k : Fin 3) (t : ℕ) (w : Sample n j) :=
  picked k w.x w.y w.tr t

def Sample.legal (k : Fin 3) (w : Sample n j) := Legal k w.x w.y w.tr

structure FixedSites (k : Fin 3) (t : ℕ) (u : Frame n j) (w : Sample n j) : Prop where
  target : ∀ v, u.P v → (Event.path k v).site t = (Event.path k w.x).site t
  last : ∀ v, u.P v → previous v t = previous w.x t
  lane : ∀ i ∈ busy k w.x w.y w.tr t, ∀ v, u.H i v →
    (Event.path k v).site t = (Event.path k (w.y i)).site t

structure LocalFacts (k : Fin 3) (t : ℕ) (u : Frame n j)
    (μ : Fin n → ℕ) (p : ℚ) (D : Finset (Fin n)) (w : Sample n j) : Prop where
  core : Core k w.x w.y w.tr t u.state μ p
  flags : Recorded k w.x w.y w.tr t u.state
  disc : Discounts k w.x w.y w.tr t D
  fixed : FixedSites k t u w
  rest : ∀ i ∉ busy k w.x w.y w.tr t, Dormant k w.x j (u.H i)
    (observed k w.x w.y w.tr t i) (owed k w.x w.y w.tr t D i)
  paid : u.factor = p * ∏ i, (owed k w.x w.y w.tr t D i : ℚ)

structure Same (k : Fin 3) (t : ℕ) (w v : Sample n j) : Prop where
  center : active k w.x w.y w.tr t = active k v.x v.y v.tr t
  dates : observed k w.x w.y w.tr t = observed k v.x v.y v.tr t

structure Stable (k : Fin 3) (q : Tariff n j) (t : ℕ) (u : Frame n j)
    (μ : Fin n → ℕ) (p : ℚ) (D : Finset (Fin n)) : Prop where
  target : Exposed k t u.P
  lanes : ∀ i, Exposed k t (u.H i)
  nn : 0 ≤ p
  localFacts : ∀ w, Sample.hit q t u w → LocalFacts k t u μ p D w
  same : ∀ w v, Sample.hit q t u w → Sample.hit q t u v → Same k t w v

def validFrame (k : Fin 3) (q : Tariff n j) (t : ℕ) (u : Frame n j) :=
  0 ≤ u.factor ∧ ∃ μ p D, Stable k q t u μ p D

variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

theorem LocalFacts.resting (z : LocalFacts k t u μ p D w) (hw : w.hit q t u) :
    Prefix.Exact.resting k w.x w.y w.tr t :=
  fun i off => ⟨_,_,z.rest i off,hw.2.2.1 i⟩

theorem hits_agree (hw : w.hit q t u) (hv : v.hit q t u) : agrees t w.tr v.tr :=
  fun i lt => (hw.2.2.2 i lt).symm.trans (hv.2.2.2 i lt)

theorem hits_due (hw : w.hit q t u) (hv : v.hit q t u) : due w.tr t = due v.tr t := by
  cases t with
  | zero => rfl
  | succ t =>
    have eq : atTime w.tr t = atTime v.tr t := by
      unfold atTime
      split
      · exact hits_agree hw hv _ (Nat.lt_succ_self _)
      · rfl
    rw [due,due,eq]

theorem Same.busy_eq (e : Same k t w v) (hw : w.hit q t u) (hv : v.hit q t u) :
    busy k w.x w.y w.tr t = busy k v.x v.y v.tr t := by
  have eq : waiting w.tr t = waiting v.tr t := by
    ext i; simp only [due_wait,hits_due hw hv]
  rw [busy,busy,eq,e.center]

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixLanes
/-! Identify the final follower and release sets directly from the
last observed date. The signed displacement uses the release frame. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

open Batch Return.OrbitBill

theorem read_active (hit : i ∈ active k x y tr (j+1)) :
    decode k x y tr i = .follow := by
  change readLane k j x (y i) (observed k x y tr (j+1) i) = _
  rw [final_active hit]
  have same : together k x (y i) (j+1) := (mem_active.mp hit).2
  simp [readLane,same]

theorem read_off (off : i ∉ active k x y tr (j+1)) :
    let r := observed k x y tr (j+1) i
    decode k x y tr i = if r = 0 then .unused else
      .gone r (displacement (releaseFrame (Event.path k x) j r) ((Event.path k (y i)).site r)) := by
  have ne : ¬together k x (y i) (observed k x y tr (j+1) i) :=
    lastObs_off (C:=central k x y i) (L:=logAt tr i) (t:=j+1) (mt mem_active.mpr off)
  change readLane k j x (y i) (observed k x y tr (j+1) i) = _
  simp only [readLane,if_neg ne]

theorem decoded_C (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) :
    (decode k x y tr).C = active k x y tr (j+1) := by
  ext u
  by_cases h : u ∈ active k x y tr (j+1)
  · simp [Pat.C,read_active h,h]
  · simp [Pat.C,read_off h,h]; split <;> simp

theorem decoded_R :
    i ∈ (decode k x y tr).R ↔ i ∉ active k x y tr (j+1) ∧ 0 < observed k x y tr (j+1) i := by
  by_cases h : i ∈ active k x y tr (j+1)
  · simp [Pat.R,read_active h,h]
  simp only [Pat.R,mem_filter,mem_univ,true_and,read_off h]
  split <;> simp_all [Nat.pos_iff_ne_zero]

theorem decoded_lane (legal : Legal k x y tr) (hit : i ∈ (decode k x y tr).R) :
    let r := observed k x y tr (j+1) i
    (decode k x y tr).r i = r ∧ (decode k x y tr).d i = signedGap k x (y i) j r ∧
      gap k x (y i) r ≠ 0 := by
  obtain ⟨off,pos⟩ := decoded_R.mp hit
  obtain ⟨u,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have ne : ¬central k x y i (observed k x y tr (j+1) i) :=
    lastObs_off (C:=central k x y i) (L:=logAt tr i) (t:=j+1) (mt mem_active.mpr off)
  obtain ⟨small,site⟩ := touched_gap legal (final_touch eq).2
  have bd := (signed_abs k x (y i) j (u+1)).trans_le small
  have disp := displacement_eq (by omega) (by omega) (signed_site j site)
  rw [eq] at ne
  have nz := mt (centered_lift small site).mpr ne
  simp [Pat.r,Pat.d,read_off off,eq,disp,nz]

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixDecodedCost
/-! The decoded cost waives the largest fee in each block. The
transition only waives one eligible fee, which suffices for an upper bound. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

open Batch Return.OrbitBill

theorem pat_bound (P : Pat n) (D : Finset (Fin n))
    (ok : ∀ i ∈ D, i ∈ P.R ∧ (P.d i).natAbs ≠ 1)
    (inj : Set.InjOn (fun i => (P.r i-1)/4) ↑D) :
    P.cost ≤ ∏ i ∈ P.R \ D, (priorFee (P.d i) : ℚ) := by
  refine rebate_bound P.R D (extraBlocks P.R P.r P.d) (fun i => (P.r i-1)/4)
    (fun i => (priorFee (P.d i) : ℚ)) (blockFee P.R P.r P.d)
    (fun i hi => (ok i hi).1) (fun i _ => Nat.cast_nonneg _) ?_ ?_ inj ?_
  · intro b _
    unfold blockFee
    split <;> norm_num
  · intro i hi
    exact mem_image.mpr ⟨i,mem_filter.mpr (ok i hi),rfl⟩
  · intro i hi
    obtain ⟨mem,extra⟩ := ok i hi
    unfold priorFee blockFee
    rw [if_neg extra]
    by_cases e : (P.d i).natAbs = 2
    · rw [if_pos e]; split <;> norm_num
    · rw [if_neg e,if_pos ⟨i,mem,extra,rfl,e⟩]; norm_num

theorem decoded_cost (h : Legal k x y tr) {D : Finset (Fin n)}
    (disc : Discounts k x y tr (j+1) D) :
    (decode k x y tr).cost ≤ ∏ i, (owed k x y tr (j+1) D i : ℚ) := by
  let P := decode k x y tr
  have ok (i : Fin n) (hi : i ∈ D) : i ∈ P.R ∧ (P.d i).natAbs ≠ 1 := by
    obtain ⟨u,_,_,_,big,eq,off⟩ := disc.dates i hi
    have m : i ∈ P.R := decoded_R.mpr ⟨off,by rw [eq]; omega⟩
    refine ⟨m,?_⟩
    have de : P.d i = _ := (decoded_lane h m).2.1
    rw [de,signed_abs,eq]
    omega
  have inj : Set.InjOn (fun i => (P.r i-1)/4) ↑D := by
    intro i hi l hl eq
    have time (u : Fin n) (m : u ∈ D) : P.r u = _ := (decoded_lane h (ok u m).1).1
    dsimp only at eq
    rw [time i hi,time l hl] at eq
    exact disc.distinct hi hl eq
  refine le_trans (pat_bound P D ok inj) (le_of_eq ?_)
  rw [←prod_subset (subset_univ (P.R \ D)) (f:=fun i => (owed k x y tr (j+1) D i : ℚ)) ?_]
  · apply prod_congr rfl
    intro i hi
    obtain ⟨m,no⟩ := mem_sdiff.mp hi
    obtain ⟨off,pos⟩ := decoded_R.mp m
    have de : P.d i = _ := (decoded_lane h m).2.1
    simp only [owed,busy,waiting_done,union_empty,off,pos.ne',no,or_self,if_false,de,priorFee,signed_abs]
  · intro i _ miss
    by_cases hit : i ∈ active k x y tr (j+1)
    · simp [owed,busy,hit]
    by_cases z : observed k x y tr (j+1) i = 0
    · simp [owed,z]
    have m : i ∈ P.R := decoded_R.mpr ⟨hit,Nat.pos_of_ne_zero z⟩
    have yes : i ∈ D := Classical.byContradiction fun no => miss (mem_sdiff.mpr ⟨m,no⟩)
    simp [owed,yes]

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixLabel
/-! Match the decoded profile to the final counters and flags. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

open Batch Return.OrbitBill

theorem decoded_bit (h : Legal k x y tr) (a b : ℕ) :
    let D := decode k x y tr
    bit D.R (observed k x y tr (j+1)) D.d a b =
      present (∃ u, a ≤ u ∧ u < b ∧ finalExtra k x y tr u) := by
  let D := decode k x y tr
  let r := observed k x y tr (j+1)
  have oddGap (i : Fin n) (m : i ∈ D.R) :
      (D.d i).natAbs ≠ 1 ↔ 2 ≤ (gap k x (y i) (r i)).natAbs := by
    obtain ⟨_,de,nz⟩ := decoded_lane h m
    change (decode k x y tr |>.d i).natAbs ≠ 1 ↔ _
    rw [de,signed_abs]
    unfold r
    omega
  have iff : (odd D.R r D.d a b).Nonempty ↔ ∃ u, a ≤ u ∧ u < b ∧ finalExtra k x y tr u := by
    constructor
    · rintro ⟨i,hit⟩
      obtain ⟨mem,extra⟩ := mem_filter.mp hit
      obtain ⟨m,lo,hi⟩ := mem_filter.mp mem
      have big := (oddGap i m).mp extra
      obtain ⟨off,pos⟩ := decoded_R.mp m
      obtain ⟨u,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      change r i = u+1 at eq
      rw [eq] at big lo hi
      exact ⟨u,by omega,by omega,i,off,eq,big⟩
    · rintro ⟨u,lo,hi,i,off,eq,big⟩
      have m : i ∈ D.R := decoded_R.mpr ⟨off,by rw [eq]; omega⟩
      change r i = u+1 at eq
      exact ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨m,by rw [eq]; omega,by rw [eq]; omega⟩,
        (oddGap i m).mpr (by rw [eq];exact big)⟩⟩
  change bit D.R r D.d a b = _
  unfold bit present
  simp only [iff]

theorem decoded_label (h : Legal k x y tr) :
    let r := rowFor k n j
    let now := present (0 < finalCount k x y tr r.block)
    let tag := windowBit r (finalExtra k x y tr)
    (decode k x y tr).label j = packed n (finalCount k x y tr r.start)
      (now + tag 2 + tag 1) (if j%4 = 0 then tag 0 else 0) := by
  let r := rowFor k n j
  let D := decode k x y tr
  let d := observed k x y tr (j+1)
  have times (i : Fin n) (m : i ∈ D.R) : D.r i = d i := (decoded_lane h m).1
  have lanes (i : Fin n) : i ∈ D.R ↔ i ∉ active k x y tr (j+1) ∧ 0 < d i := decoded_R
  have up (i : Fin n) : d i ≤ r.last+1 := (lastObs_bound _ _ _).1
  have block : j - j%4 = r.block := by unfold r Row.block rowFor; dsimp; omega
  have recent := recent_eq (r:=r) lanes up
  have now := book_current (r:=r) lanes up
  dsimp only at recent
  rw [Pat.label,decoded_C,profileOf_congr times (fun i _ => rfl) j]
  simp only [profileOf,block,finalCount]
  rw [recent,now]
  simp only [D,d,decoded_bit h]
  unfold windowBit present
  simp only [Nat.reduceSub,Nat.reduceMul,Nat.sub_zero]
  first | rfl | congr 3 <;> split_ifs <;> first | rfl | contradiction

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixMass
/-!
Projected profile mass. The integer numerator is shared across all
subsequent uses of one profile. The cap is included exactly once.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
noncomputable section

def exactPrefixRow (k : Fin 3) (n j : ℕ) : Prefix.Exact.Row := ⟨16 * 2^k.val, n, j⟩

def exactPrefixMass (k : Fin 3) (n j : ℕ) (p : Profile) : ℚ :=
  Load.unitCap k * ((Prefix.Exact.numerator Prefix.Exact.rankPrice (exactPrefixRow k n j)
    p.recent p.high p.mid : ℚ) / 2^256)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixTariff
/-! Plug the rank-averaged fee into the frame induction. Only legal
completions with the specified label require a positive allowance. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
open RankMask Batch Return.OrbitBill

def tariff (k : Fin 3) (p : Profile) : Tariff n j :=
  fun tr x y => (offer k p tr x.1 (fun i => (y i).1)).price

theorem tariff_nn (k : Fin 3) (p : Profile) (tr : Trace n j) (x : Ticket) (y : Bucket n) :
    0 ≤ tariff k p tr x y := by
  apply mul_nonneg (offer_nn _ _ _ _ _)
  exact prod_nonneg fun b _ => (piece_bounds _ b).1

private theorem legal_route (w : Ticket) (v : Bucket n) (tr : Trace n j) :
    Legal k (dummy w.1) (dummy ∘ fun i => (v i).1) tr ↔ Legal k w v tr := by
  constructor <;> intro h <;> exact ⟨h.single,h.double,h.idle,h.last⟩

theorem possible_legal {tr : Trace n j} {y : Bucket n}
    (e : possible k tr x.1 (fun i => (y i).1)) : Legal k x y tr := by
  obtain ⟨w,b,v,a,own,s,h,ex,ey,ok,ends,hy,rfl⟩ := e
  have hv : dummy ∘ (fun i => (v i).1) = dummy ∘ (fun i => (y i).1) :=
    funext fun i => congrArg dummy (ey i)
  have good := (legal_route w v _).mpr (replay_legal (y:=v) h s ok ends hy)
  rw [ex,hv] at good
  exact (legal_route x y _).mp good

theorem tariff_pos {p : Profile} {tr : Trace n j} {y : Bucket n}
    (pos : 0 < tariff k p tr x y) :
    Legal k x y tr ∧ (decode k x y tr).label j = p ∧
      tariff k p tr x y = (decode k x y tr).cost * (calendar k x y tr).tests.cost := by
  simp only [tariff,TraceQuote.price,offer] at pos ⊢
  split at pos
  · rename_i h
    rw [if_pos h]
    exact ⟨possible_legal (x:=x) (y:=y) h.1,h.2,rfl⟩
  · simp at pos

theorem of_induction (k : Fin 3) (hn : 0 < n) (hj : j < 44) (p : Profile)
    (proof : Frame.Proof k rankPrice p.recent p.high p.mid (tariff (n:=n) (j:=j) k p)) :
    census k hn hj p ≤ exactPrefixMass k n j p := by
  refine (census_trace k hn hj p).trans (mul_le_mul_of_nonneg_left ?_ (Load.capPos _))
  rw [trace_on_tickets]
  exact proof.bound

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixTerminal
/-! At the last date the actual fee is covered by the unwaived lane
fees and the accrued rank product. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

open RankMask Batch Return.OrbitBill

theorem terminal_price (lo : 12 ≤ j) (P : Profile) {D : Finset (Fin n)}
    (z : Core k x y tr (j+1) s μ p) (flags : Recorded k x y tr (j+1) s)
    (disc : Discounts k x y tr (j+1) D) (pos : 0 < tariff k P tr x y) :
    tariff k P tr x y ≤ (p * ∏ i, (owed k x y tr (j+1) D i : ℚ)) *
      terminal (rowFor k n j) P.recent P.high P.mid s := by
  obtain ⟨legal,label,price⟩ := tariff_pos pos
  have ok : compatible (rowFor k n j) s P.recent P.high P.mid = true := by
    rw [←label,decoded_label legal]
    exact final_compatible legal lo z flags
  rw [price,terminal,if_pos ok,mul_one,mul_comm p]
  have hs : 0 ≤ (calendar k x y tr).tests.cost :=
    prod_nonneg fun b _ => (piece_bounds _ b).1
  exact mul_le_mul (decoded_cost legal disc) ((accrued_final _ _).trans z.rank.cost)
    hs (prod_nonneg fun i _ => Nat.cast_nonneg _)

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixFirstFrame
/-! Establish both endpoints of the induction on product frames. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

variable {o : Fin (Event.width k)} {S : Finset (Fin n)}

theorem first_active (hw : w.hit q 0 (Frame.first k o S)) :
    active k w.x w.y w.tr 0 = S := by
  have parent : Event.owner k w.x = o := hw.2.1
  have hy : history (ownerLane k (fixedOwner k o) S) w.y := hw.2.2.1
  rw [←ownerExact] at hy
  rw [active_zero,parent,←fixed_eq k o]
  exact hy

theorem zero_site {a b : Ticket} (e : Event.owner k a = Event.owner k b) :
    (Event.path k a).site 0 = (Event.path k b).site 0 :=
  by
    have h := congrArg Fin.val e
    exact Fin.ext h

theorem first_facts (hw : w.hit q 0 (Frame.first k o S)) :
    LocalFacts k 0 (Frame.first k o S) (fun _ => 0) 1 ∅ w := by
  have parent : Event.owner k w.x = o := hw.2.1
  have act := first_active hw
  have busyEq : busy k w.x w.y w.tr 0 = S := by simp [busy,act,waiting_zero]
  refine ⟨?_,signals_zero _ _ rfl _ _,Discounts.none _ _ _ _,⟨?_,?_,?_⟩,?_,?_⟩
  · have core := core_start k w.x w.y w.tr
    rw [act] at core
    exact core
  · intro v hv
    exact zero_site ((show Event.owner k v = o from hv).trans parent.symm)
  · intro v hv
    rfl
  · intro i hi v hv
    rw [busyEq] at hi
    have same (a : Ticket) (ha : (Frame.first (j:=j) k o S).H i a) :
        Event.owner k a = o := by
      simpa [Frame.first,ownerLane,hi,fixed_eq] using ha
    exact zero_site ((same v hv).trans (same _ (hw.2.2.1 i)).symm)
  · intro i off
    rw [busyEq] at off
    have time : observed k w.x w.y w.tr 0 i = 0 := rfl
    simp only [owed,time,true_or,or_true,if_true]
    apply Dormant.virgin
    funext a
    simp [Frame.first,ownerLane,off,parent,fixed_eq]
  · simp [Frame.first,owed,observed,lastObs_zero]

theorem valid_first (k : Fin 3) (q : Tariff n j) (o : Fin (Event.width k)) (S : Finset (Fin n)) :
    validFrame k q 0 (Frame.first k o S) := by
  refine ⟨zero_le_one,fun _ => 0,1,∅,?_,?_,zero_le_one,fun _ => first_facts,?_⟩
  · intro a ha m v b hv
    change Event.owner k (Wide.replace v a b) = o
    apply Fin.ext
    simp only [Event.owner,Wide.owner]
    exact congrArg Fin.val (show Event.owner k v = o from hv)
  · intro i a ha m v b hv
    have eq : Event.owner k (Wide.replace v a b) = Event.owner k v := by
      apply Fin.ext
      simp only [Event.owner,Wide.owner]
    simpa only [Frame.first,ownerLane,eq] using hv
  · intro w v hw hv
    exact ⟨(first_active hw).trans (first_active hv).symm,rfl⟩

theorem valid_done (lo : 12 ≤ j) (P : Profile)
    (ok : validFrame k (tariff k P) (j+1) u) (a : Ticket) (b : Fin n → Ticket)
    (ha : u.P a) (hb : history u.H b) :
    tariff k P u.prefixTrace a b ≤ u.factor * terminal (rowFor k n j) P.recent P.high P.mid u.state := by
  by_cases pos : 0 < tariff k P u.prefixTrace a b
  · obtain ⟨_,μ,p,D,z⟩ := ok
    have facts := z.localFacts ⟨a,b,u.prefixTrace⟩ ⟨pos,ha,hb,fun _ _ => rfl⟩
    rw [facts.paid]
    exact terminal_price lo P facts.core facts.flags facts.disc pos
  · exact le_trans (le_of_not_gt pos) (mul_nonneg ok.1 (by unfold terminal; split <;> norm_num))

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixCut
/-! A refinement fixes the target turn, fixes the site and turn of
every observed lane, and fixes the parent sites of the new pair. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}


def Sample.cut (k : Fin 3) (t : ℕ) (H : Conditions n) (w : Sample n j) (i : Fin n) : Ticket → Prop :=
  if i ∈ touched k w.x w.y w.tr t then
    fun a => pin k t (H i) ((Event.path k (w.y i)).site t) a ∧ Event.turn a t = Event.turn (w.y i) t
  else if i ∈ waiting w.tr (t+1) then pin k (t+1) (H i) ((Event.path k (w.y i)).site (t+1))
  else H i

def Sample.targetCut (t : ℕ) (P : Ticket → Prop) (w : Sample n j) (a : Ticket) :=
  P a ∧ Event.turn a t = Event.turn w.x t

theorem cut_ready (hi : t < 46) (z : Stable k q t u μ p D) (w : Sample n j) (i : Fin n) :
    Exposed k (t+1) (w.cut k t u.H i) := by
  unfold Sample.cut
  split
  · exact ((pin_ready (z.lanes i) le_rfl hi.le _).later (Nat.le_succ t)).both (exposedDir k hi _)
  split
  · exact pin_ready (z.lanes i) (Nat.le_succ _) hi _
  · exact (z.lanes i).later (Nat.le_succ t)

theorem cut_off (off : i ∉ busy k w.x w.y w.tr t ∪ newUses w.tr t) :
    w.cut k t u.H i = u.H i := by
  simp only [mem_union,newUses,not_or] at off
  simp [Sample.cut,touched,off.1,off.2.1,off.2.2]

theorem cut_self (hw : w.hit q t u) (k : Fin 3) : history (w.cut k t u.H) w.y := by
  intro i
  have h := hw.2.2.1 i
  unfold Sample.cut
  split
  · exact ⟨⟨h,rfl⟩,rfl⟩
  split
  · exact ⟨h,rfl⟩
  · exact h

theorem cut_old {a : Ticket} (h : w.cut k t u.H i a) : u.H i a := by
  unfold Sample.cut at h
  split at h
  · exact h.1.1
  split at h
  · exact h.1
  · exact h

theorem cut_site {a : Ticket} (h : w.cut k t u.H i a)
    (mem : i ∈ touched k w.x w.y w.tr t ∨ i ∈ waiting w.tr (t+1)) :
    (Event.path k a).site (t+1) = (Event.path k (w.y i)).site (t+1) := by
  unfold Sample.cut at h
  split at h
  · have turn : (Event.path k a).dir t = (Event.path k (w.y i)).dir t := h.2
    rw [Path.follows,Path.follows,h.1.2,turn]
  · rename_i off
    rw [if_pos (mem.resolve_left off)] at h
    exact h.2

theorem cut_look {a : Ticket} (h : w.cut k t u.H i a)
    (mem : i ∈ touched k w.x w.y w.tr t) :
    (Event.path k a).site t = (Event.path k (w.y i)).site t ∧
      Event.turn a t = Event.turn (w.y i) t := by
  rw [Sample.cut,if_pos mem] at h
  exact ⟨h.1.2,h.2⟩

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixRefine
/-! A refined box is specified by one representative completion.
Every completion in the box has the same new sites on the observed lanes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

structure Refines (k : Fin 3) (t : ℕ) (u : Frame n j) (w v : Sample n j) : Prop where
  target : w.targetCut t u.P v.x
  lanes : history (w.cut k t u.H) v.y
  trace : agrees (t+1) w.tr v.tr

theorem refines_self (hw : w.hit q t u) (k : Fin 3) : Refines k t u w w :=
  ⟨⟨hw.2.1,rfl⟩,cut_self hw k,fun _ _ => rfl⟩

theorem Refines.old (e : Refines k t u w v) (hw : w.hit q t u) (pos : 0 < q v.tr v.x v.y) :
    v.hit q t u :=
  ⟨pos,e.target.1,fun i => cut_old (e.lanes i),
    fun i lt => (hw.2.2.2 i lt).trans (e.trace i (Nat.lt_succ_of_lt lt))⟩

theorem Refines.action (e : Refines k t u w v) : atTime v.tr t = atTime w.tr t := by
  unfold atTime
  split
  · exact (e.trace _ (Nat.lt_succ_self _)).symm
  · rfl

theorem Refines.touch (e : Refines k t u w v) (hw : w.hit q t u)
    (hv : v.hit q t u) (same : Same k t w v) :
    touched k v.x v.y v.tr t = touched k w.x w.y w.tr t := by
  have eq : singles v.tr t = singles w.tr t := by ext i; simp only [singles_iff,e.action]
  rw [touched,touched,eq,same.busy_eq hw hv]

theorem Refines.new_wait (e : Refines k t u w v) :
    waiting v.tr (t+1) = waiting w.tr (t+1) := by
  ext i
  simp only [waiting_iff,e.action]

theorem target_step (z : FixedSites k t u w) {a : Ticket} (h : w.targetCut t u.P a) :
    (Event.path k a).site (t+1) = (Event.path k w.x).site (t+1) := by
  have bit : (Event.path k a).dir t = (Event.path k w.x).dir t := h.2
  rw [Path.follows,Path.follows,z.target a h.1,bit]

theorem Refines.same (e : Refines k t u w v) (hw : w.hit q t u)
    (hv : v.hit q t u) (z : Stable k q t u μ p D) : Same k (t+1) w v := by
  have old := z.same _ _ hw hv
  have touch := e.touch hw hv old
  constructor
  · ext i
    rw [active_next,active_next,touch]
    apply and_congr_right
    intro m
    unfold central
    rw [cut_site (e.lanes i) (.inl m),target_step (z.localFacts w hw).fixed e.target]
  · rw [observed_next,observed_next,touch,old.dates]

theorem Refines.fixed (e : Refines k t u w v) (hw : w.hit q t u)
    (hv : v.hit q t u) (z : Stable k q t u μ p D) (child : Frame n j)
    (P : child.P = w.targetCut t u.P) (H : child.H = w.cut k t u.H) :
    FixedSites k (t+1) child v := by
  have old := (z.localFacts w hw).fixed
  constructor
  · intro a ha
    rw [P] at ha
    exact (target_step old ha).trans (target_step old e.target).symm
  · intro a ha
    rw [P] at ha
    exact ha.2.trans e.target.2.symm
  · intro i hit a ha
    rw [H] at ha
    rw [busy,(e.same hw hv z).center.symm,e.new_wait] at hit
    have m := (mem_union.mp hit).imp_left fun u => (active_next.mp u).1
    exact (cut_site ha m).trans (cut_site (e.lanes i) m).symm

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixCoherent
/-! The fee of an off-center lane is fixed by its last observed
displacement. No condition on a subsequently unobserved site is needed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

def Coincide (k : Fin 3) (t : ℕ) (w v : Sample n j) :=
  ∀ i, let r := observed k w.x w.y w.tr t i
       0 < r → gap k w.x (w.y i) r = gap k v.x (v.y i) r

def Coherent (k : Fin 3) (q : Tariff n j) (t : ℕ) (u : Frame n j) :=
  validFrame k q t u ∧ ∀ w v, w.hit q t u → v.hit q t u → Coincide k t w v

theorem owed_eq (hw : w.hit q t u) (hv : v.hit q t u)
    (e : Same k t w v) (g : Coincide k t w v) (D : Finset (Fin n)) :
    owed k w.x w.y w.tr t D = owed k v.x v.y v.tr t D := by
  funext i
  simp only [owed,←e.busy_eq hw hv,←e.dates]
  by_cases pos : 0 < observed k w.x w.y w.tr t i
  · rw [g i pos]
  · simp [Nat.eq_zero_of_not_pos pos]

theorem same_gap {a b c d : Ticket}
    (e : (Event.path k a).site t = (Event.path k b).site t)
    (f : (Event.path k c).site t = (Event.path k d).site t) :
    gap k a c t = gap k b d t := by
  unfold gap
  rw [e,f]

theorem Refines.coincide (z : Stable k q t u μ p D)
    (hw : w.hit q t u) (hv : v.hit q t u) (e : Refines k t u w v)
    (g : Coincide k t w v) : Coincide k (t+1) w v := by
  intro i
  rw [observed_next]
  dsimp only [observedAt]
  split
  · rename_i hit
    intro _
    exact same_gap (target_step (z.localFacts w hw).fixed e.target).symm
      (cut_site (e.lanes i) (.inl hit)).symm
  · exact g i

theorem Refines.rest (z : Stable k q t u μ p D) (hw : w.hit q t u) (hv : v.hit q t u)
    (e : Refines k t u w v) (legal : v.legal k) (hi : t < 46) (le : t ≤ j)
    {E : Finset (Fin n)} (disc : Discounts k v.x v.y v.tr (t+1) E)
    (eq : ∀ i ∉ touched k v.x v.y v.tr t, i ∈ E ↔ i ∈ D)
    (off : i ∉ busy k v.x v.y v.tr (t+1)) :
    Dormant k v.x j (w.cut k t u.H i) (observed k v.x v.y v.tr (t+1) i)
      (owed k v.x v.y v.tr (t+1) E i) := by
  have touch := e.touch hw hv (z.same w v hw hv)
  by_cases hit : i ∈ touched k v.x v.y v.tr t
  · have time : observed k v.x v.y v.tr (t+1) i = t+1 := by
      rw [observed_next,observedAt,if_pos hit]
    obtain ⟨small,site⟩ := touched_gap legal hit
    have nz : gap k v.x (v.y i) (t+1) ≠ 0 := by
      intro zero
      exact off (mem_union_left _ (active_next.mpr ⟨hit,(centered_lift small site).mpr zero⟩))
    rw [time,owed_next legal E hit]
    apply Dormant.released (d:=gap k v.x (v.y i) (t+1))
    · refine ⟨by omega,nz,small,cut_ready hi z w i,?_⟩
      intro a ha
      have m : i ∈ touched k w.x w.y w.tr t := touch ▸ hit
      rw [cut_site ha (.inl m),←cut_site (e.lanes i) (.inl m)]
      exact site
    · by_cases m : i ∈ E
      · obtain ⟨a,lt,late,_,_,_,_⟩ := disc.dates i m
        right
        exact ⟨by omega,by simp [releaseCost,m]⟩
      · left; simp [releaseCost,nz,m]
  · have out : i ∉ busy k v.x v.y v.tr t ∪ newUses v.tr t := by
      rw [←observation_cover]
      exact fun m => (mem_union.mp m).elim off hit
    have out' : i ∉ busy k w.x w.y w.tr t ∪ newUses w.tr t := by
      rw [←observation_cover]
      simpa only [busy,e.new_wait,touch,←(e.same hw hv z).center] using
        (show i ∉ busy k v.x v.y v.tr (t+1) ∪ touched k v.x v.y v.tr t from
          fun m => (mem_union.mp m).elim off hit)
    rw [cut_off out',owed_carry eq out,observed_next,observedAt,if_neg hit]
    exact (z.localFacts v hv).rest i (fun m => out (mem_union_left _ m))

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixCutProb
/-! The old busy lanes supply independent bits. All changes outside
the busy and newly activated lanes have unit likelihood ratio. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

theorem busy_cut (z : LocalFacts k t u μ p D w)
    (hit : i ∈ busy k w.x w.y w.tr t) :
    w.cut k t u.H i = fun a => u.H i a ∧ Event.turn a t = Event.turn (w.y i) t := by
  have mem : i ∈ touched k w.x w.y w.tr t := mem_union_left _ hit
  funext a
  rw [Sample.cut,if_pos mem]
  exact propext (and_congr_left fun _ => ⟨And.left,fun h => ⟨h,z.fixed.lane i hit a h⟩⟩)

theorem cut_factor {A : Finset (Fin n)} (old new : Conditions n) (g : Fin n → ℚ)
    (off : ∀ i ∉ A, new i = old i)
    (on : ∀ i ∈ A, probability (new i) ≤ probability (old i) * g i) :
    probability (history new) ≤ probability (history old) * ∏ i ∈ A, g i := by
  rw [historyProb,historyProb,←prod_sdiff (subset_univ A),
    ←prod_sdiff (subset_univ A) (f:=fun i => probability (old i)),mul_assoc]
  have e : ∏ i ∈ univ \ A, probability (new i) = ∏ i ∈ univ \ A, probability (old i) := by
    apply prod_congr rfl
    intro i hi
    rw [off i (mem_sdiff.mp hi).2]
  rw [e,←prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => probNN _) on)
    (prod_nonneg fun _ _ => probNN _)

theorem cut_probability (z : Stable k q t u μ p D) (hw : w.hit q t u) (h : w.legal k)
    (hi : t < 46) (g : Fin n → ℚ)
    (on : ∀ i ∈ newUses w.tr t, probability (w.cut k t u.H i) ≤ probability (u.H i) * g i) :
    probability (history (w.cut k t u.H)) ≤ probability (history u.H) *
      ((1/2)^(busy k w.x w.y w.tr t).card * ∏ i ∈ newUses w.tr t, g i) := by
  let A := busy k w.x w.y w.tr t
  let B := newUses w.tr t
  let f : Fin n → ℚ := fun i => if i ∈ A then 1/2 else g i
  have legal : Legal k w.x w.y w.tr := h
  have dis : Disjoint A B := disjoint_left.mpr fun i a b => Prefix.Exact.Legal.inactive legal b a
  have eq : ∏ i ∈ A ∪ B, f i = (1/2)^A.card * ∏ i ∈ B, g i := by
    rw [prod_union dis]
    congr 1
    · rw [←prod_const]
      exact prod_congr rfl fun _ m => if_pos m
    · exact prod_congr rfl fun _ m => if_neg (Prefix.Exact.Legal.inactive legal m)
  rw [←eq]
  apply cut_factor _ _ _ (fun _ off => cut_off off)
  intro i mem
  rcases mem_union.mp mem with a|b
  · rw [busy_cut (z.localFacts w hw) a,turnExact (z.lanes i) hi]
    simp [f,A,a]
  · simpa [f,A,Prefix.Exact.Legal.inactive legal b] using on i b

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixPendingCost
/-! The pending pair pays exactly the two factors used in the
direction average. The outer offset is always nonzero. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

open PairPrice

theorem waiting_set {l : Bool → Fin n} (e : due tr t = some l) (a : Bool) :
    waiting tr t = insert (l a) {l (!a)} := by
  ext u
  rw [due_wait]
  constructor
  · rintro ⟨m,z,eq,rfl⟩
    rw [e] at eq
    cases Option.some.inj eq
    cases z <;> cases a <;> simp
  · intro hit
    rcases mem_insert.mp hit with rfl|m
    · exact ⟨l,a,e,rfl⟩
    · exact ⟨l,!a,e,(mem_singleton.mp m).symm⟩

theorem due_ne (h : Legal k x y tr) {l : Bool → Fin n} (e : due tr t = some l) (a : Bool) :
    l a ≠ l (!a) := by
  obtain ⟨u,_,p⟩ := due_iff.mp e
  exact fun eq => (by cases a <;> decide : a ≠ !a) (pair_injective h u l p eq)

theorem pending_cost (h : Legal k x y tr) (t : ℕ) (b : Bool) :
    (∏ i ∈ waiting tr t, releaseCost k x y t (waived k x y tr t b) i) =
      (drawAt x y tr t).charge (queued tr t) b (previous x t) := by
  rw [←due_queued]
  cases e : due tr t with
  | none =>
    have nil : waiting tr t = ∅ := by ext i; simp [due_wait,e]
    rw [nil,prod_empty]
    rfl
  | some l =>
    let a := previous x t
    have ne := due_ne h e a
    rw [waiting_set e a,prod_insert (by simpa using ne),prod_singleton]
    have nz : gap k x (y (l (!a))) (t+1) ≠ 0 := by
      have big : 2 ≤ (gap k x (y (l (!a))) (t+1)).natAbs := (outer_hit h e).2
      omega
    have inner : l a ∉ waived k x y tr t b := by
      cases b
      · simp [waived,waive]
      · simpa only [waived,waive,if_true,e,mem_singleton] using ne
    have outer : l (!a) ∈ waived k x y tr t b ↔ b = true := by
      cases b <;> simp [waived,waive,e,a]
    simp only [releaseCost,inner,or_false,outer,nz,false_or]
    obtain ⟨u,time,p⟩ := due_iff.mp e
    subst t
    rw [pair_gap h p,pair_gap h p]
    simp only [Draw.charge,drawAt,e,Option.isSome_some,if_true]
    rfl

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixDirectCost
/-! Extract the raw pin probability from each plan and pay for
new releases from the two types of transition fees. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

def Plan.raw (r : Row) (t : ℕ) (d : Fin n → ℕ) : Plan n → ℚ
  | .idle => 1
  | .direct _ i _ far =>
    (if far then unitRate (lanePoint r d t 1024 i) else unitRate (lanePoint r d t 2049 i)) / 2
  | .pair _ _ i u =>
    unitRate (lanePoint r d (t+1) 1024 i) * unitRate (lanePoint r d (t+1) 1023 u)

def Plan.fee (discount : Bool) : Plan n → ℕ
  | .direct _ _ v f => if !v && f && !discount then 2 else 1
  | _ => 1

theorem Plan.mass_eq (r : Row) (t : ℕ) (s : State) (d : Fin n → ℕ) (p : Plan n) :
    Plan.mass r t s d p = p.raw r t d * p.fee (rebate r t s && !s.pending) := by
  cases p <;> simp [Plan.mass,Plan.raw,Plan.fee,apply_ite (Nat.cast : ℕ → ℚ)]

theorem single_waived (h : Legal k x y tr) (b : Bool) {v : Bool}
    (e : atTime tr t = some (.inl (i,v))) :
    i ∈ waived k x y tr t b ↔ (b && !queued tr t && !v && decide (¬central k x y i t)) = true := by
  rw [←due_queued]
  cases q : due tr t with
  | none =>
    cases b <;> cases v <;> cases f : decide (¬central k x y i t) <;>
      simp [waived,waive,q,selection,e,f,Plan.alternate]
  | some l =>
    have off := Prefix.Exact.Legal.inactive h (t:=t) (mem_union_left _ (singles_iff.mpr ⟨v,e⟩))
    have ne : i ≠ l (!(previous x t)) :=
      fun eq => off (mem_union_right _ (due_wait.mpr ⟨_,_,q,eq.symm⟩))
    cases b <;> simp [waived,waive,q,ne]

theorem single_cost (h : Legal k x y tr) (t : ℕ) (b : Bool) :
    (∏ i ∈ singles tr t, releaseCost k x y t (waived k x y tr t b) i) =
      (selection k x y tr t).fee (b && !queued tr t) := by
  cases e : atTime tr t with
  | none =>
    have nil : singles tr t = ∅ := by ext u; simp [singles_iff,e]
    simp [nil,selection,e,Plan.fee]
  | some a =>
    cases a with
    | inr l =>
      have nil : singles tr t = ∅ := by ext u; simp [singles_iff,e]
      simp [nil,selection,e,Plan.fee]
    | inl q =>
      obtain ⟨u,v⟩ := q
      have one : singles tr t = {u} := by ext i; simp [singles_iff,e,eq_comm]
      rw [one,prod_singleton]
      have lift := (actual_service h e).2.2.1
      simp only [selection,e,Plan.fee,releaseCost,single_waived h b e,lift,
        priorFee,←Int.natAbs_eq_zero,direct_size]
      cases v <;> cases decide (¬central k x y u t) <;> cases (b && !queued tr t) <;> decide

theorem release_product (h : Legal k x y tr) (t : ℕ) (b : Bool) :
    (∏ i ∈ touched k x y tr t, (releaseCost k x y t (waived k x y tr t b) i : ℚ)) =
      ((drawAt x y tr t).charge (queued tr t) b (previous x t) : ℚ) *
        (selection k x y tr t).fee (b && !queued tr t) := by
  have dis : Disjoint (busy k x y tr t) (singles tr t) := by
    exact disjoint_left.mpr fun i hb hs => Prefix.Exact.Legal.inactive h (mem_union_left _ hs) hb
  rw [←Nat.cast_prod,touched,prod_union dis,busy,prod_union (busy_disjoint h t),
    prod_eq_one (fun _ hi => active_unit _ hi),one_mul,pending_cost h,single_cost h,Nat.cast_mul]

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixPinPrice
/-! For newly used lanes charge a point rate to the previous
account. A single also specifies one direction. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

theorem exact_pair_site (h : Legal k w.x w.y w.tr) {l : Bool → Fin n}
    (e : atTime w.tr t = some (.inr l)) (b : Bool) :
    (Event.path k (w.y (l b))).site (t+1) = pairSite (Event.path k w.x) t b := by
  unfold atTime at e
  split at e
  · rename_i lt
    obtain ⟨off,serve⟩ := (h.double ⟨t,lt⟩ l e).2 b
    exact other_only off serve
  · contradiction

def laneRate (k : Fin 3) (w : Sample n j) (t : ℕ) (a : ℕ) (g : GoalSite) (i : Fin n) :=
  unitRate (lanePoint (rowFor k n j) (observed k w.x w.y w.tr t) a g.distance i)

theorem laneRate_eq (k : Fin 3) (w : Sample n j) (t a : ℕ) (g : GoalSite) (i : Fin n) :
    laneRate k w t a g i = rate k a g (observed k w.x w.y w.tr t i == 0) := by
  simp only [laneRate,unitRate,lanePoint,rowFor,rate,unit,Nat.cast_pow,Nat.cast_ofNat]

theorem pair_pin_price (z : LocalFacts k t u μ p D w) (h : Legal k w.x w.y w.tr)
    (hj : j < 44) (lt : t < j) {l : Bool → Fin n}
    (e : atTime w.tr t = some (.inr l)) (b : Bool) :
    let g := if b = Event.turn w.x t then GoalSite.alternate else GoalSite.outer
    probability (w.cut k t u.H (l b)) ≤ probability (u.H (l b)) *
      (owed k w.x w.y w.tr t D (l b) * laneRate k w t (t+1) g (l b)) := by
  have hit : l b ∈ waiting w.tr (t+1) := waiting_iff.mpr ⟨l,b,e,rfl⟩
  have old := z.rest _ (Prefix.Exact.Legal.inactive h (mem_union_right _ hit))
  have time := z.core.counts.time (l b)
  have dist := pair_distance (Event.path k w.x) t b
  have de : (Event.path k w.x).dir t = Event.turn w.x t := rfl
  rw [de] at dist
  dsimp only
  rw [Sample.cut,if_neg (Prefix.Exact.Legal.wait_off h hit),if_pos hit,exact_pair_site h e,laneRate_eq]
  split <;> rename_i eq
  · rw [if_pos eq] at dist
    exact old.price (time.trans (Nat.le_succ _)) lt (by omega) dist
  · rw [if_neg eq] at dist
    exact old.price (time.trans (Nat.le_succ _)) lt (by omega) dist

theorem single_pin_price (z : LocalFacts k t u μ p D w) (h : Legal k w.x w.y w.tr)
    (hj : j < 44) (lt : t < j) {v : Bool} (e : atTime w.tr t = some (.inl (i,v))) :
    probability (w.cut k t u.H i) ≤ probability (u.H i) *
      (owed k w.x w.y w.tr t D i * (selection k w.x w.y w.tr t).raw (rowFor k n j) t
        (observed k w.x w.y w.tr t)) := by
  have hit : i ∈ singles w.tr t := singles_iff.mpr ⟨v,e⟩
  have old := z.rest _ (Prefix.Exact.Legal.inactive h (mem_union_left _ hit))
  have time := z.core.counts.time i
  let far := decide (¬central k w.x w.y i t)
  have dist := direct_distance (Event.path k w.x) t far
  have paid := old.price time lt.le (by omega) dist
  rw [←laneRate_eq k w t t _ i] at paid
  have touch : i ∈ touched k w.x w.y w.tr t := mem_union_right _ hit
  rw [Sample.cut,if_pos touch,(actual_service h e).1,pin_turn old.exposed time (by omega)]
  refine le_trans (mul_le_mul_of_nonneg_right paid (by norm_num)) ?_
  apply le_of_eq
  simp only [selection,e,Plan.raw,mul_assoc,←mul_div_assoc,mul_one]
  unfold laneRate far
  split <;> rfl

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixSamePick
/-! Completions selecting the same physical choice are covered by
one representative. Active lanes are specified by the survivor set,
the others by the ordered service bits and the selected sites. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

variable (z : Stable k q t u μ p D) (hw : w.hit q t u) (hv : v.hit q t u)
  (eq : v.pick k t = w.pick k t)

theorem pick_target (eq : v.pick k t = w.pick k t) : Event.turn v.x t = Event.turn w.x t := by
  rw [←(actual_draw v.x v.y v.tr t).1,←(actual_draw w.x w.y w.tr t).1]
  exact congrArg (fun a => a.draw.c) eq

theorem pick_action (eq : v.pick k t = w.pick k t) : atTime v.tr t = atTime w.tr t := by
  have plan : selection k v.x v.y v.tr t = selection k w.x w.y w.tr t := congrArg Choice.plan eq
  rw [←selected_action k v.x v.y,←selected_action k w.x w.y,plan,pick_target eq]

include z hw hv eq

theorem pick_busy (m : i ∈ busy k w.x w.y w.tr t) : Event.turn (v.y i) t = Event.turn (w.y i) t := by
  rcases mem_union.mp m with a|d
  · have keep : survivors k v.x v.y v.tr t = survivors k w.x w.y w.tr t :=
      congrArg Choice.keep eq
    have iff := Finset.ext_iff.mp keep i
    simp only [survivors,mem_filter,←(z.same _ _ hw hv).center,a,true_and,pick_target eq] at iff
    have aux (a b c : Bool) : (a = c ↔ b = c) → a = b := by revert a b c; decide
    exact aux _ _ _ iff
  · obtain ⟨l,b,dueEq,rfl⟩ := due_wait.mp d
    have bits : drawAt v.x v.y v.tr t = drawAt w.x w.y w.tr t := congrArg Choice.draw eq
    have prev := (z.localFacts w hw).fixed.last _ hv.2.1
    simp only [drawAt,←hits_due hw hv,dueEq,prev] at bits
    have choices : b = previous w.x t ∨ b = !(previous w.x t) := by
      cases b <;> cases previous w.x t <;> decide
    rcases choices with rfl|rfl
    · exact congrArg Draw.d bits
    · exact congrArg Draw.e bits

theorem pick_direct (h : Legal k v.x v.y v.tr) (g : Legal k w.x w.y w.tr)
    (m : i ∈ singles w.tr t) :
    (Event.path k (v.y i)).site t = (Event.path k (w.y i)).site t ∧
    Event.turn (v.y i) t = Event.turn (w.y i) t := by
  obtain ⟨b,e⟩ := singles_iff.mp m
  have act := (pick_action eq).trans e
  have plan : selection k v.x v.y v.tr t = selection k w.x w.y w.tr t := congrArg Choice.plan eq
  simp only [selection,act,e,Plan.direct.injEq] at plan
  have same := (z.localFacts w hw).fixed.target _ hv.2.1
  have bit : (Event.path k v.x).dir t = (Event.path k w.x).dir t := pick_target eq
  have far : decide (¬central k v.x v.y i t) = decide (¬central k w.x w.y i t) := plan.2.2.2
  rw [(actual_service h act).1,(actual_service g e).1,(actual_service h act).2.1,
    (actual_service g e).2.1,far,pick_target eq,directSite,directSite,bit,same]
  exact ⟨rfl,rfl⟩

theorem pick_pending (h : Legal k v.x v.y v.tr) (g : Legal k w.x w.y w.tr)
    (m : i ∈ waiting w.tr (t+1)) :
    (Event.path k (v.y i)).site (t+1) = (Event.path k (w.y i)).site (t+1) := by
  obtain ⟨l,b,e,rfl⟩ := waiting_iff.mp m
  have same := (z.localFacts w hw).fixed.target _ hv.2.1
  have bit : (Event.path k v.x).dir t = (Event.path k w.x).dir t := pick_target eq
  rw [exact_pair_site h ((pick_action eq).trans e),exact_pair_site g e]
  unfold pairSite Sibling
  rw [same,bit]

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixChild
/-! Use one refined product frame for each realized choice. The
representative supplies its trace prefix and the new account balance. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

variable {l r : List (Fin n)}

theorem pick_refines (z : Stable k q t u μ p D) (hw : w.hit q t u) (hv : v.hit q t u)
    (eq : v.pick k t = w.pick k t) (h : Legal k v.x v.y v.tr) (g : Legal k w.x w.y w.tr) :
    Refines k t u w v := by
  refine ⟨⟨hv.2.1,pick_target eq⟩,?_,?_⟩
  · intro i
    unfold Sample.cut
    have old := hv.2.2.1 i
    split
    · rename_i hit
      rcases mem_union.mp hit with m|m
      · exact ⟨⟨old,(z.localFacts w hw).fixed.lane i m _ old⟩,pick_busy z hw hv eq m⟩
      · obtain ⟨site,bit⟩ := pick_direct z hw hv eq h g m
        exact ⟨⟨old,site⟩,bit⟩
    split
    · rename_i hit
      exact ⟨old,pick_pending z hw hv eq h g hit⟩
    · exact old
  · intro i hi
    by_cases lt : i.val < t
    · exact hits_agree hw hv _ lt
    have e : t = i.val := by omega
    subst t
    simpa [atTime,i.isLt] using (pick_action eq).symm

def resetAt (k : Fin 3) (t : ℕ) (u : Frame n j) := u.state.reset (rowFor k n j) t

def nextDiscount (k : Fin 3) (t : ℕ) (u : Frame n j) (D : Finset (Fin n)) (w : Sample n j) :=
  D ∪ waived k w.x w.y w.tr t (rebate (rowFor k n j) t (resetAt k t u))

def nextMarks (k : Fin 3) (t : ℕ) (u : Frame n j) (μ : Fin n → ℕ)
    (l : List (Fin n)) (w : Sample n j) :=
  splitAt μ (survivors k w.x w.y w.tr t) l u.state.marks

def nextRank (k : Fin 3) (t : ℕ) (u : Frame n j) (μ : Fin n → ℕ)
    (p : ℚ) (l : List (Fin n)) (w : Sample n j) :=
  p * multiplier rankPrice (rowFor k n j) t (resetAt k t u)
    (nextMarks k t u μ l w) (physicalMove k w.x w.y w.tr t)

def nextMask (k : Fin 3) (t : ℕ) (μ : Fin n → ℕ) (w : Sample n j) :=
  advanceMask (rowFor k n j) t ((calendar k w.x w.y w.tr).helpers t) μ

def childFrame (k : Fin 3) (t : ℕ) (u : Frame n j) (μ : Fin n → ℕ)
    (p : ℚ) (D : Finset (Fin n)) (l : List (Fin n)) (w : Sample n j) : Frame n j :=
  ⟨w.tr,w.targetCut t u.P,w.cut k t u.H,
    target (rowFor k n j) t (resetAt k t u) (nextMarks k t u μ l w)
      (physicalMove k w.x w.y w.tr t),
    nextRank k t u μ p l w * ∏ i, (owed k w.x w.y w.tr (t+1) (nextDiscount k t u D w) i : ℚ)⟩

theorem child_hit :
    v.hit q (t+1) (childFrame k t u μ p D l w) ↔ 0 < q v.tr v.x v.y ∧ Refines k t u w v :=
  ⟨fun hv => ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2⟩,fun ⟨pos,e⟩ => ⟨pos,e.target,e.lanes,e.trace⟩⟩

theorem nextRank_nn (nn : 0 ≤ p) : 0 ≤ nextRank k t u μ p l w := by
  apply mul_nonneg nn
  unfold multiplier
  dsimp only
  split <;> positivity

theorem nextDiscount_ok (z : LocalFacts k t u μ p D w) (g : Legal k w.x w.y w.tr) (le : t ≤ j) :
    Discounts k w.x w.y w.tr (t+1) (nextDiscount k t u D w) :=
  z.disc.next g (Signals.reset z.flags) le

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixRepresent
/-! Only realized choices need child frames. Keep one representative
for each occurrence in the list and charge it at most once. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

variable {l r : List (Fin n)}

variable {A B : Type}

def oneRep (R : A → B → Prop) (a : A) : List B :=
  if h : ∃ b, R a b then [h.choose] else []

theorem rep_spec {R : A → B → Prop} {a : A} {b : B} (m : b ∈ oneRep R a) : R a b := by
  unfold oneRep at m
  split at m
  · rename_i h
    obtain rfl := List.mem_singleton.mp m
    exact h.choose_spec
  · contradiction

theorem rep_exists {R : A → B → Prop} {a : A} {b : B} (m : R a b) :
    ∃ c ∈ oneRep R a, R a c := by
  have h : ∃ b, R a b := ⟨b,m⟩
  rw [oneRep,dif_pos h]
  exact ⟨_,List.mem_singleton_self _,h.choose_spec⟩

theorem reps_le (R : A → B → Prop) (L : List A) (g : A → ℚ) (f : B → ℚ)
    (nn : ∀ a, 0 ≤ g a) (bound : ∀ a b, R a b → f b ≤ g a) :
    ((L.flatMap (oneRep R)).map f).sum ≤ (L.map g).sum := by
  rw [sum_bind]
  apply List.sum_le_sum
  intro a _
  unfold oneRep
  split
  · rename_i h
    simpa only [List.map_singleton,List.sum_singleton] using bound a _ h.choose_spec
  · simpa using nn a

def realized (k : Fin 3) (q : Tariff n j) (t : ℕ) (u : Frame n j) (a : Choice n)
    (w : Sample n j) := w.hit q t u ∧ w.pick k t = a

def offered (k : Fin 3) (t : ℕ) (u : Frame n j) (w : Sample n j) :=
  physicalChoices (previous w.x t) (rowFor k n j) t (resetAt k t u)
    (busy k w.x w.y w.tr t) (observed k w.x w.y w.tr t) (active k w.x w.y w.tr t)

theorem offered_mem (z : Stable k q t u μ p D) (hw : w.hit q t u) (hv : v.hit q t u)
    (h : Legal k v.x v.y v.tr) (le : t ≤ j) : v.pick k t ∈ offered k t u w := by
  have e := z.same _ _ hw hv
  have a := z.localFacts w hw
  have b := z.localFacts v hv
  rw [offered,e.busy_eq hw hv,e.dates,e.center,←a.fixed.last _ hv.2.1]
  exact picked_mem b.core h (b.resting hv) le

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixDistribution
/-! A common charge for all representatives of a fixed choice.
Summing these charges uses the enumerated transition budget. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

variable {l r : List (Fin n)}

def chargeChoice (k : Fin 3) (t : ℕ) (u : Frame n j) (μ : Fin n → ℕ)
    (l : List (Fin n)) (w : Sample n j) (f : State → ℚ) (a : Choice n) :=
  probability u.P * (u.factor * (probability (history u.H) *
    (1/2)^(active k w.x w.y w.tr t).card *
    Choice.cost (previous w.x t) (rowFor k n j) t (resetAt k t u)
      (observed k w.x w.y w.tr t) μ l rankPrice f a))

theorem chargeChoice_nn (pos : 0 ≤ u.factor) (k : Fin 3) (t : ℕ) (μ : Fin n → ℕ)
    (l : List (Fin n)) (w : Sample n j) (f : State → ℚ) (nn : ∀ s, 0 ≤ f s) (a : Choice n) :
    0 ≤ chargeChoice k t u μ l w f a := by
  apply mul_nonneg (probNN _)
  apply mul_nonneg pos
  apply mul_nonneg (mul_nonneg (probNN _) (by positivity))
  exact mul_nonneg (draw_weight _ _ _ _) (plan_nn _ _ _ _ _ _ _
    (fun v => resume_nn _ _ _ _ _ _ v nn) _)

theorem charge_sum (z : Stable k q t u μ p D) (hw : w.hit q t u)
    (pos : 0 ≤ u.factor) (hi : t < 46)
    (ids : Tracks (active k w.x w.y w.tr t) μ u.state.marks l r)
    (f : State → ℚ) (nn : ∀ s, 0 ≤ f s) :
    ((offered k t u w).map (chargeChoice k t u μ l w f)).sum ≤
      Frame.allowance u (step rankPrice (rowFor k n j) t f) := by
  have facts := z.localFacts w hw
  have sub : l.toFinset ⊆ active k w.x w.y w.tr t :=
    fun i m => ids.inside i (List.mem_toFinset.mp m)
  have marks : (resetAt k t u).marks.active = l.map μ := by
    unfold resetAt State.reset; split <;> exact ids.left
  have center : (resetAt k t u).center = (active k w.x w.y w.tr t).card := by
    unfold resetAt State.reset; split <;> exact facts.core.center
  have bound := choices_bound facts.core.counts.reset (previous w.x t) rankPrice f nn u.state
    rfl u.H _ hi (fun i _ => z.lanes i) l ids.distinct sub μ marks center
  have total := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound pos) (probNN u.P)
  rw [mul_list_sum,mul_list_sum,mul_list_sum,List.map_map,List.map_map,List.map_map] at total
  refine le_trans total (le_of_eq ?_)
  unfold Frame.allowance weight
  ring

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixResult
/-! The positive completions of a refinement select the same
survivor set, pending bits and plan as the representative. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

variable (z : Stable k q t u μ p D) (hw : w.hit q t u) (hv : v.hit q t u)
  (e : Refines k t u w v)

include z hw hv e

theorem Refines.keep_eq :
    survivors k v.x v.y v.tr t = survivors k w.x w.y w.tr t := by
  rw [survivors,survivors,←(z.same _ _ hw hv).center,e.target.2]
  apply filter_congr
  intro i m
  have hit : i ∈ touched k w.x w.y w.tr t := mem_union_left _ (mem_union_left _ m)
  rw [(cut_look (e.lanes i) hit).2]

theorem Refines.draw_eq : drawAt v.x v.y v.tr t = drawAt w.x w.y w.tr t := by
  have last := (z.localFacts w hw).fixed.last _ hv.2.1
  unfold drawAt
  rw [←hits_due hw hv,last,e.target.2]
  cases eq : due w.tr t with
  | none => rfl
  | some l =>
    have bit (b : Bool) : Event.turn (v.y (l b)) t = Event.turn (w.y (l b)) t := by
      have m : l b ∈ waiting w.tr t := due_wait.mpr ⟨l,b,eq,rfl⟩
      exact (cut_look (e.lanes _) (mem_union_left _ (mem_union_right _ m))).2
    simp only [bit]

theorem Refines.plan_eq :
    selection k v.x v.y v.tr t = selection k w.x w.y w.tr t := by
  have same := z.same _ _ hw hv
  have eq : freshAt k v.x v.y v.tr t = freshAt k w.x w.y w.tr t := by
    funext i
    apply Bool.eq_iff_iff.mpr
    unfold freshAt
    rw [decide_eq_true_eq,decide_eq_true_eq,counted,counted,same.dates,same.busy_eq hw hv]
  simp only [selection,e.action,eq,e.target.2]
  cases a : atTime w.tr t with
  | none => rfl
  | some act =>
    cases act with
    | inr l => rfl
    | inl uv =>
      obtain ⟨i,b⟩ := uv
      have m : i ∈ touched k w.x w.y w.tr t := mem_union_right _ (singles_iff.mpr ⟨b,a⟩)
      have site := (cut_look (e.lanes i) m).1
      have target := (z.localFacts w hw).fixed.target _ hv.2.1
      have iff : central k v.x v.y i t ↔ central k w.x w.y i t := by
        unfold central; rw [site,target]
      simp only [iff]

theorem Refines.pick_eq : v.pick k t = w.pick k t := by
  simp only [Sample.pick,picked,e.keep_eq z hw hv,e.draw_eq z hw hv,e.plan_eq z hw hv]

theorem Refines.waived_eq (b : Bool) :
    waived k v.x v.y v.tr t b = waived k w.x w.y w.tr t b := by
  rw [waived,waived,←hits_due hw hv,e.plan_eq z hw hv,(z.localFacts w hw).fixed.last _ hv.2.1]

theorem Refines.move_eq (h : Legal k v.x v.y v.tr) (g : Legal k w.x w.y w.tr) (le : t ≤ j) :
    physicalMove k v.x v.y v.tr t = physicalMove k w.x w.y w.tr t := by
  have eq (b : Sample n j) (hb : b.hit q t u) (ok : Legal k b.x b.y b.tr) :
      (b.pick k t).move (rowFor k n j) t (u.state.reset (rowFor k n j) t) (previous b.x t) =
        physicalMove k b.x b.y b.tr t := by
    have c := (z.localFacts b hb).core
    have center : (u.state.reset (rowFor k n j) t).center = (active k b.x b.y b.tr t).card := by
      unfold State.reset; split <;> exact c.center
    exact picked_move ok le center (state_pending ok c.counts.reset center)
  rw [←eq v hv h,←eq w hw g,e.pick_eq z hw hv,(z.localFacts w hw).fixed.last _ hv.2.1]

theorem Refines.helpers_eq (g : Legal k w.x w.y w.tr) (h : Legal k v.x v.y v.tr) :
    (calendar k v.x v.y v.tr).helpers t = (calendar k w.x w.y w.tr).helpers t := by
  have center := (z.same _ _ hw hv).center
  have test : groupTest k v.x v.y v.tr t ↔ groupTest k w.x w.y w.tr t := by
    have mode : modeOf v.x v.y v.tr t = modeOf w.x w.y w.tr t := by
      rw [←(actual_draw v.x v.y v.tr t).2.2,←(actual_draw w.x w.y w.tr t).2.2,
        e.draw_eq z hw hv,(z.localFacts w hw).fixed.last _ hv.2.1,
        ←due_queued,←due_queued,←hits_due hw hv]
    simp only [groupTest,e.action,←survivors_card,e.keep_eq z hw hv,←center,
      (mode_spec h t).2.1,(mode_spec g t).2.1,mode,←due_queued,←hits_due hw hv]
  have send : sends v.tr t = sends w.tr t := by funext i; unfold sends; rw [e.action]
  simp only [calendar,test,←center,send]

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixChildFacts
/-! Transport the local state update across the positive completions
of the representative's refined box. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

variable {l r : List (Fin n)}

def SoundTrace (k : Fin 3) (q : Tariff n j) :=
  ∀ w : Sample n j, 0 < q w.tr w.x w.y → Legal k w.x w.y w.tr

def Listed (k : Fin 3) (t : ℕ) (u : Frame n j) (μ : Fin n → ℕ)
    (l r : List (Fin n)) (w : Sample n j) :=
  Tracks (active k w.x w.y w.tr t) μ u.state.marks l r

theorem Listed.change (ids : Listed k t u μ l r w) (e : Same k t w v) :
    Listed k t u μ l r v := by
  unfold Listed
  rw [←e.center]
  exact ids

theorem child_facts (sound : SoundTrace k q) (hj : j < 44) (le : t ≤ j)
    (ok : Coherent k q t u) (z : Stable k q t u μ p D)
    (hw : w.hit q t u) (ids : Listed k t u μ l r w)
    (next : v.hit q (t+1) (childFrame k t u μ p D l w)) :
    LocalFacts k (t+1) (childFrame k t u μ p D l w) (nextMask k t μ w)
      (nextRank k t u μ p l w) (nextDiscount k t u D w) v := by
  obtain ⟨pos,e⟩ := child_hit.mp next
  have hv := e.old hw pos
  have g := sound w hw.1
  have h := sound v pos
  have facts := z.localFacts v hv
  have tracks := ids.change (z.same w v hw hv)
  have move := e.move_eq z hw hv h g le
  have keep := e.keep_eq z hw hv
  have help := e.helpers_eq z hw hv g h
  have disc : nextDiscount k t u D v = nextDiscount k t u D w := by
    rw [nextDiscount,nextDiscount,e.waived_eq z hw hv]
  have nextD := nextDiscount_ok facts h le
  rw [disc] at nextD
  refine ⟨?_,?_,nextD,e.fixed hw hv z _ rfl rfl,?_,?_⟩
  · have step := legal_advance facts.core h hj le (facts.resting hv) tracks
    dsimp only at step
    rw [keep,move,help] at step
    exact step
  · have flags := facts.flags.step h facts.core.center (nextMarks k t u μ l w)
    dsimp only at flags
    rw [move] at flags
    exact flags
  · intro i off
    apply e.rest z hw hv h (by omega) le nextD _ off
    intro a no
    rw [←disc,nextDiscount,mem_union]
    exact or_iff_left (fun m => no (waived_spec h _ m).2.1)
  · have self : w.hit q (t+1) (childFrame k t u μ p D l w) :=
      child_hit.mpr ⟨hw.1,refines_self hw k⟩
    have fees := owed_eq self next (e.same hw hv z)
      (e.coincide z hw hv (ok.2 w v hw hv)) (nextDiscount k t u D w)
    simp only [childFrame,fees]

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixValidChild
/-! Stability of the account, active set and rank register does not
depend on which representative was used to build the child. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

variable {l r : List (Fin n)}

theorem valid_child (sound : SoundTrace k q) (hj : j < 44) (le : t ≤ j)
    (ok : Coherent k q t u) (z : Stable k q t u μ p D)
    (hw : w.hit q t u) (ids : Listed k t u μ l r w) :
    Coherent k q (t+1) (childFrame k t u μ p D l w) := by
  let a := childFrame k t u μ p D l w
  have fixed (v : Sample n j) (hit : v.hit q (t+1) a) :
      Same k (t+1) w v ∧ Coincide k (t+1) w v := by
    obtain ⟨pos,e⟩ := child_hit.mp hit
    have hv := e.old hw pos
    exact ⟨e.same hw hv z,e.coincide z hw hv (ok.2 w v hw hv)⟩
  have hi : t < 46 := by omega
  have nn : 0 ≤ nextRank k t u μ p l w := nextRank_nn z.nn
  refine ⟨⟨mul_nonneg nn (prod_nonneg fun _ _ => Nat.cast_nonneg _),
    nextMask k t μ w,_,nextDiscount k t u D w,?_,cut_ready hi z w,nn,
    fun v hv => child_facts sound hj le ok z hw ids hv,?_⟩,?_⟩
  · exact (z.target.later (Nat.le_succ t)).both (exposedDir k hi _)
  · intro b c hb hc
    obtain ⟨ab,_⟩ := fixed b hb
    obtain ⟨ac,_⟩ := fixed c hc
    exact ⟨ab.center.symm.trans ac.center,ab.dates.symm.trans ac.dates⟩
  · intro b c hb hc i
    obtain ⟨ab,bg⟩ := fixed b hb
    have cg := (fixed c hc).2
    rw [←ab.dates]
    dsimp only
    intro pos
    exact (bg i pos).symm.trans (cg i pos)

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixFrameCover
/-! Choose one representative per realized choice and cover every
positive completion of the parent. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

variable {l r : List (Fin n)}

def children (k : Fin 3) (q : Tariff n j) (t : ℕ) (u : Frame n j)
    (μ : Fin n → ℕ) (p : ℚ) (D : Finset (Fin n)) (l : List (Fin n)) (w : Sample n j) :=
  ((offered k t u w).flatMap (oneRep (realized k q t u))).map (childFrame k t u μ p D l)

theorem children_valid (sound : SoundTrace k q) (hj : j < 44) (le : t ≤ j)
    (ok : Coherent k q t u) (z : Stable k q t u μ p D)
    (hw : w.hit q t u) (ids : Listed k t u μ l r w) :
    ∀ a ∈ children k q t u μ p D l w, Coherent k q (t+1) a := by
  intro a m
  obtain ⟨b,hit,rfl⟩ := List.mem_map.mp m
  obtain ⟨c,_,mem⟩ := List.mem_flatMap.mp hit
  have hb := (rep_spec mem).1
  exact valid_child sound hj le ok z hb (ids.change (z.same w b hw hb))

theorem children_cover (sound : SoundTrace k q) (le : t ≤ j)
    (z : Stable k q t u μ p D) (hw : w.hit q t u) (l : List (Fin n))
    (hv : v.hit q t u) :
    ∃ a ∈ children k q t u μ p D l w, Frame.holds (t+1) a v.x v.y v.tr := by
  have h := sound v hv.1
  have mem := offered_mem z hw hv h le
  have real : realized k q t u (v.pick k t) v := ⟨hv,rfl⟩
  obtain ⟨b,bm,hb,eq⟩ := rep_exists real
  have e := pick_refines z hb hv eq.symm h (sound b hb.1)
  refine ⟨childFrame k t u μ p D l b,?_,e.target,e.lanes,e.trace⟩
  exact List.mem_map.mpr ⟨b,List.mem_flatMap.mpr ⟨_,mem,bm⟩,rfl⟩

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixNewPrice
/-! Factor out the product of the old fees for exactly the lanes
awakened by the new action. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

theorem new_price (z : Stable k q t u μ p D) (hw : w.hit q t u)
    (h : Legal k w.x w.y w.tr) (hj : j < 44) (le : t ≤ j) :
    let A := busy k w.x w.y w.tr t
    let N := newUses w.tr t
    let r := rowFor k n j
    let d := observed k w.x w.y w.tr t
    let raw := (selection k w.x w.y w.tr t).raw r t d
    probability (history (w.cut k t u.H)) ≤ probability (history u.H) *
      ((1/2)^A.card * ((∏ i ∈ N, (owed k w.x w.y w.tr t D i : ℚ)) * raw)) := by
  let N := newUses w.tr t
  let f := owed k w.x w.y w.tr t D
  let raw := (selection k w.x w.y w.tr t).raw (rowFor k n j) t (observed k w.x w.y w.tr t)
  suffices ∃ g : Fin n → ℚ, (∏ i ∈ N, g i) = raw ∧
      ∀ i ∈ N, probability (w.cut k t u.H i) ≤ probability (u.H i) * (f i * g i) by
    obtain ⟨g,prod,paid⟩ := this
    have bound := cut_probability z hw h (by omega) (fun i => (f i : ℚ) * g i) paid
    rw [prod_mul_distrib,prod] at bound
    exact bound
  have facts := z.localFacts w hw
  unfold N
  cases e : atTime w.tr t with
  | none =>
    rw [uses_idle e]
    exact ⟨fun _ => 1,by simp [raw,selection,e,Plan.raw],by simp⟩
  | some a =>
    have lt : t < j := by by_contra no; simp [atTime,no] at e
    cases a with
    | inl uv =>
      obtain ⟨i,v⟩ := uv
      rw [uses_single e]
      refine ⟨fun _ => raw,prod_singleton _ _,?_⟩
      intro l m
      obtain rfl := mem_singleton.mp m
      exact single_pin_price facts h hj lt e
    | inr l =>
      let c := Event.turn w.x t
      have pick : w.tr ⟨t,lt⟩ = some (.inr l) := by simpa [atTime,lt] using e
      have ne : l c ≠ l (!c) := fun eq => (by cases c <;> decide : c ≠ !c)
        (pair_injective h ⟨t,lt⟩ l pick eq)
      have uses : newUses w.tr t = insert (l c) {l (!c)} := by
        rw [(uses_pair e).1,←(uses_pair e).2]
        exact waiting_set (due_iff.mpr ⟨⟨t,lt⟩,rfl,pick⟩) c
      let g (i : Fin n) := laneRate k w t (t+1)
        (if i = l c then GoalSite.alternate else GoalSite.outer) i
      rw [uses]
      refine ⟨g,?_,?_⟩
      · rw [prod_insert (by simpa using ne),prod_singleton]
        simp only [g,if_pos rfl,if_neg ne.symm,raw,selection,e,Plan.raw]
        rfl
      · intro i hi
        rcases mem_insert.mp hi with rfl|m
        · have pay := pair_pin_price facts h hj lt e c
          simpa only [f,g,c,if_true] using pay
        · obtain rfl := mem_singleton.mp m
          have pay := pair_pin_price facts h hj lt e (!c)
          have diff : (!c) ≠ Event.turn w.x t := by unfold c; cases Event.turn w.x t <;> decide
          simpa only [f,g,if_neg ne.symm,if_neg diff] using pay

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixPayLaw
/-! Cancel the cost of each newly activated lane against its old
account and divide by two for every exposed bit. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

variable {l r : List (Fin n)}

private theorem normalize_bits (a : ℕ) (b : Bool) :
    (1/2 : ℚ) * (1/2)^(a + 2*b.toNat) =
      (1/2)^a * (1/(if b then 8 else 2)) := by
  rw [pow_add]
  cases b <;> norm_num <;> ring

theorem pay_law (P H J old used fresh p r f raw : ℚ) (a : ℕ) (b : Bool)
    (wait direct : ℕ) (hp : 0 ≤ P) (hr : 0 ≤ p*r) (hn : 0 ≤ fresh) (hf : 0 ≤ f)
    (pay : J ≤ H * ((1/2)^(a+2*b.toNat) * (used * raw)))
    (balance : fresh * used = old * ((wait:ℚ) * direct)) :
    (P * (1/2) * J) * (p*r*fresh*f) ≤
      P * (p * old * (H * (1/2)^a *
        ((wait:ℚ)/(if b then 8 else 2) * (raw * direct * (r*f))))) := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left pay (mul_nonneg hp (by norm_num))) (mul_nonneg (mul_nonneg hr hn) hf)) ?_
  apply le_of_eq
  calc
    _ = P * p * H * ((1/2) * (1/2)^(a+2*b.toNat)) * raw * (fresh*used) * r * f := by ring
    _ = _ := by rw [normalize_bits,balance]; ring

set_option maxHeartbeats 400000 in
theorem child_pay (z : Stable k q t u μ p D) (hw : w.hit q t u)
    (g : Legal k w.x w.y w.tr) (hj : j < 44) (le : t ≤ j) (l : List (Fin n))
    (f : State → ℚ) (nn : ∀ s, 0 ≤ f s) :
    Frame.allowance (childFrame k t u μ p D l w) f ≤
      probability u.P * (u.factor * (probability (history u.H) *
        (1/2)^(active k w.x w.y w.tr t).card *
        Choice.cost (previous w.x t) (rowFor k n j) t (resetAt k t u)
          (observed k w.x w.y w.tr t) μ l rankPrice f (w.pick k t))) := by
  have facts := z.localFacts w hw
  let s := resetAt k t u
  let b := rebate (rowFor k n j) t s
  have center : s.center = (active k w.x w.y w.tr t).card := by
    unfold s resetAt State.reset; split <;> exact facts.core.center
  have pend : s.pending = queued w.tr t := state_pending g facts.core.counts.reset center
  have balance := facts.disc.account g le
    (A:=waived k w.x w.y w.tr t b) (fun _ m => (waived_spec g b m).2.1)
  rw [release_product g] at balance
  have pay := new_price z hw g hj le
  dsimp only at pay
  rw [busy_size g] at pay
  have turn : probability (w.targetCut t u.P) = probability u.P * (1/2) :=
    turnExact z.target (by omega) _
  have move := picked_move g le center pend
  simp only [Frame.allowance,childFrame,weight,turn,facts.paid,Choice.cost,Plan.cost,
    Plan.mass_eq,Sample.pick,picked,Draw.weight,resume]
  unfold Choice.move picked at move
  dsimp only at move
  rw [move,pend]
  simp only [nextRank,nextDiscount,nextMarks]
  have marks : (resetAt k t u).marks = u.state.marks := by
    unfold resetAt State.reset; split <;> rfl
  rw [marks]
  apply pay_law (used:=∏ i ∈ newUses w.tr t, (owed k w.x w.y w.tr t D i : ℚ))
  · exact probNN _
  · exact nextRank_nn (k:=k) (t:=t) (u:=u) (μ:=μ) (l:=l) (w:=w) z.nn
  · exact prod_nonneg fun _ _ => Nat.cast_nonneg _
  · exact nn _
  · exact pay
  · exact balance

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixFrameStep
/-! Sum the representative bounds and discharge the one-step
obligation of the frame induction. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

variable {l r : List (Fin n)}

theorem children_sum (sound : SoundTrace k q) (hj : j < 44) (le : t ≤ j)
    (ok : Coherent k q t u) (z : Stable k q t u μ p D)
    (hw : w.hit q t u) (ids : Listed k t u μ l r w)
    (f : State → ℚ) (nn : ∀ s, 0 ≤ f s) :
    ((children k q t u μ p D l w).map fun a => Frame.allowance a f).sum ≤
      Frame.allowance u (step rankPrice (rowFor k n j) t f) := by
  rw [children,List.map_map]
  refine le_trans ?_ (charge_sum z hw ok.1.1 (by omega) ids f nn)
  apply reps_le _ _ _ _ (chargeChoice_nn ok.1.1 k t μ l w f nn)
  intro a b h
  obtain ⟨hb,rfl⟩ := h
  have same := z.same w b hw hb
  have prev := (z.localFacts w hw).fixed.last _ hb.2.1
  unfold chargeChoice
  rw [same.center,same.dates,←prev]
  exact child_pay z hb (sound b hb.1) hj le l f nn

theorem frame_step (sound : SoundTrace k q) (hj : j < 44)
    (le : t ≤ j) (ok : Coherent k q t u) :
    ∃ L : List (Frame n j), (∀ a ∈ L, Coherent k q (t+1) a) ∧
    (∀ x y b, 0 < q b x y → Frame.holds t u x y b →
      ∃ a ∈ L, Frame.holds (t+1) a x y b) ∧
    ∀ f : State → ℚ, (∀ z, 0 ≤ f z) →
      (L.map fun a => Frame.allowance a f).sum ≤
        Frame.allowance u (step rankPrice (rowFor k n j) t f) := by
  by_cases alive : ∃ w : Sample n j, w.hit q t u
  · obtain ⟨w,hw⟩ := alive
    obtain ⟨μ,p,D,z⟩ := ok.1.2
    obtain ⟨l,r,tracks⟩ := (z.localFacts w hw).core.rank.registered
    have ids : Listed k t u μ l r w := tracks
    exact ⟨_,children_valid sound hj le ok z hw ids,
      fun x y b pos hold => children_cover (v:=⟨x,y,b⟩) sound le z hw l ⟨pos,hold⟩,
      children_sum sound hj le ok z hw ids⟩
  · refine ⟨[],by simp,?_,?_⟩
    · intro x y b pos hold
      exact (alive ⟨⟨x,y,b⟩,pos,hold⟩).elim
    · intro f nn
      rw [List.map_nil,List.sum_nil]
      exact mul_nonneg (mul_nonneg (probNN _) (probNN _))
        (mul_nonneg ok.1.1 (step_nn _ _ _ f nn _))

end Prefix.Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactPrefixBound
/-! Unconditional prefix certificate for the projected census.
The recurrence does not need an upper bound on the lane count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix.Exact
theorem initial_coherent (k : Fin 3) (q : Tariff n j) (o : Fin (Event.width k)) (S : Finset (Fin n)) :
    Coherent k q 0 (Frame.first k o S) := by
  refine ⟨valid_first k q o S,?_⟩
  intro w v hw hv i
  simp [observed,lastObs_zero]

def certificate (k : Fin 3) (hj : j < 44) (lo : 12 ≤ j) (p : Profile) :
    Frame.Proof k rankPrice p.recent p.high p.mid (tariff (n:=n) (j:=j) k p) where
  valid := Coherent k (tariff k p)
  nn := tariff_nn k p
  start := initial_coherent k (tariff k p)
  done := fun _ h => valid_done lo p h.1
  next := fun _ le _ ok => frame_step (k:=k) (q:=tariff (n:=n) (j:=j) k p)
    (fun _ pos => (tariff_pos pos).1) hj le ok

end Prefix.Exact

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
end

section -- Uniform2754LateExactWeightedTerminal
/-! Weighted terminal bound (UNTESTED). Requested by bramcohen-w5 through primary.
The weights of the live endpoint classes `(a, h, z)` that are compatible with a state `s` at row
`r`, each bounded by `C * U^a * H^h * Z^z`, sum to at most the four-flag product of the statement.
Proof: compatible indices have `a = s.count`, `h` in a window of width at most one and `z` at most
`extra`; injectivity of `(a, h, z)` turns the sum into a sum over the window times the `z` range. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

open Finset

theorem compatible_iff (r : Row) (s : State) (a h z : ℕ) (hc : compatible r s a h z = true) :
    a = s.count ∧
      min s.count ((s.flags.testBit 3 || s.center != 0).toNat + (s.flags.testBit 2).toNat +
        (if r.last == r.block then (s.flags.testBit 1).toNat else 0)) ≤ h ∧
      h ≤ min s.count ((s.flags.testBit 3 || s.center != 0).toNat + (s.flags.testBit 2).toNat +
        (s.flags.testBit 1).toNat) ∧
      z ≤ min ((r.last % 4 == 0 && s.flags.testBit 0).toNat) (a - h) := by
  simp only [compatible, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  exact ⟨h1, by rw [← h1]; simpa only [beq_iff_eq] using h2, by rw [← h1]; exact h3, h4⟩

theorem pow_toNat (H : ℚ) (b : Bool) : H ^ b.toNat = if b then H else 1 := by
  cases b <;> simp

theorem sum_range_flag (Z : ℚ) (b : Bool) :
    ∑ q ∈ range (b.toNat + 1), Z ^ q = if b then 1 + Z else 1 := by
  cases b <;> simp [sum_range_succ]

theorem sum_window (H : ℚ) (m : ℕ) (E W : Bool) :
    ∑ p ∈ Icc (m + (if E then W.toNat else 0)) (m + W.toNat), H ^ p =
      H ^ m * (if W then (if E then H else 1 + H) else 1) := by
  cases E <;> cases W
  · simp
  · simp only [Bool.toNat_true, Bool.false_eq_true, if_false, add_zero, if_true]
    rw [Finset.sum_Icc_succ_top (Nat.le_succ m), Finset.Icc_self, Finset.sum_singleton]
    ring
  · simp
  · simp only [Bool.toNat_true, if_true]
    rw [Finset.Icc_self, Finset.sum_singleton]
    ring

theorem sum_window_trunc {H : ℚ} (hh : 1 ≤ H) (n lo hi : ℕ) (hl : lo ≤ hi) :
    ∑ p ∈ Icc (min n lo) (min n hi), H ^ p ≤ ∑ p ∈ Icc lo hi, H ^ p := by
  have hpos : ∀ p : ℕ, 0 ≤ H ^ p := fun p => pow_nonneg (by linarith) p
  by_cases hn : lo ≤ n
  · rw [min_eq_right hn]
    apply sum_le_sum_of_subset_of_nonneg
    · exact Icc_subset_Icc le_rfl (min_le_right _ _)
    · intro p _ _
      exact hpos p
  · push_neg at hn
    have h1 : min n lo = n := min_eq_left hn.le
    have h2 : min n hi = n := min_eq_left (by omega)
    rw [h1, h2, Icc_self, sum_singleton]
    calc H ^ n ≤ H ^ lo := pow_le_pow_right₀ hh hn.le
      _ ≤ ∑ p ∈ Icc lo hi, H ^ p :=
        single_le_sum (f := fun p => H ^ p) (fun p _ => hpos p) (mem_Icc.mpr ⟨le_rfl, hl⟩)

theorem core {I : Type} (S : Finset I) (a h z : I → ℕ) (w : I → ℚ)
    (inj : ∀ i ∈ S, ∀ l ∈ S, a i = a l → h i = h l → z i = z l → i = l)
    (C U H Z : ℚ) (c : 0 ≤ C) (u : 1 ≤ U) (hh : 1 ≤ H) (zz : 1 ≤ Z)
    (cap : ∀ i ∈ S, h i + z i ≤ a i → w i ≤ C * U ^ (a i) * H ^ (h i) * Z ^ (z i))
    (n : ℕ) (X Y W E B : Bool) (P : I → Prop) [DecidablePred P]
    (hP : ∀ i, P i → a i = n ∧
      min n (X.toNat + Y.toNat + (if E then W.toNat else 0)) ≤ h i ∧
      h i ≤ min n (X.toNat + Y.toNat + W.toNat) ∧ z i ≤ min B.toNat (a i - h i)) :
    (∑ i ∈ S, if P i then w i else 0) ≤
      C * U ^ n * (if B then 1 + Z else 1) * (if W then (if E then H else 1 + H) else 1) *
        (if Y then H else 1) * (if X then H else 1) := by
  classical
  have h0 : 0 ≤ H := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hU0 : 0 ≤ U := by linarith
  have hK0 : 0 ≤ C * U ^ n := mul_nonneg c (pow_nonneg hU0 n)
  have e1 : (∑ i ∈ S, if P i then w i else 0) = ∑ i ∈ S.filter P, w i := (sum_filter _ _).symm
  have hb : ∀ i ∈ S.filter P, w i ≤ (C * U ^ n) * (H ^ h i * Z ^ z i) := by
    intro i hi
    obtain ⟨hiS, hPi⟩ := mem_filter.1 hi
    obtain ⟨h1, h2, h3, h4⟩ := hP i hPi
    have hle : h i + z i ≤ a i := by omega
    have := cap i hiS hle
    rw [h1] at this
    calc w i ≤ C * U ^ n * H ^ h i * Z ^ z i := this
      _ = (C * U ^ n) * (H ^ h i * Z ^ z i) := by ring
  have hinj : Set.InjOn (fun i => (h i, z i)) ((S.filter P : Finset I) : Set I) := by
    intro i hi l hl heq
    have hi' := mem_filter.1 (Finset.mem_coe.1 hi)
    have hl' := mem_filter.1 (Finset.mem_coe.1 hl)
    have e := (hP i hi'.2).1.trans (hP l hl'.2).1.symm
    simp only [Prod.mk.injEq] at heq
    exact inj i hi'.1 l hl'.1 e heq.1 heq.2
  have hlohi : X.toNat + Y.toNat + (if E then W.toNat else 0) ≤ X.toNat + Y.toNat + W.toNat := by
    split_ifs <;> omega
  have hZs := sum_range_flag Z B
  have hHs := sum_window H (X.toNat + Y.toNat) E W
  have hHt := sum_window_trunc hh n _ _ hlohi
  have hZnn : 0 ≤ (if B then 1 + Z else 1 : ℚ) := by split_ifs <;> linarith
  calc ∑ i ∈ S, (if P i then w i else 0)
      = ∑ i ∈ S.filter P, w i := e1
    _ ≤ ∑ i ∈ S.filter P, (C * U ^ n) * (H ^ h i * Z ^ z i) := sum_le_sum hb
    _ = ∑ t ∈ (S.filter P).image (fun i => (h i, z i)), (C * U ^ n) * (H ^ t.1 * Z ^ t.2) :=
        (sum_image (f := fun t : ℕ × ℕ => (C * U ^ n) * (H ^ t.1 * Z ^ t.2)) hinj).symm
    _ ≤ ∑ t ∈ Icc (min n (X.toNat + Y.toNat + (if E then W.toNat else 0)))
          (min n (X.toNat + Y.toNat + W.toNat)) ×ˢ range (B.toNat + 1),
          (C * U ^ n) * (H ^ t.1 * Z ^ t.2) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro t ht
          obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
          obtain ⟨h1, h2, h3, h4⟩ := hP i (mem_filter.1 hi).2
          rw [mem_product, mem_Icc, mem_range]
          refine ⟨⟨h2, h3⟩, ?_⟩
          show z i < B.toNat + 1
          omega
        · intro t _ _
          exact mul_nonneg hK0 (mul_nonneg (pow_nonneg h0 _) (pow_nonneg hZ0 _))
    _ = (C * U ^ n) *
          ((∑ p ∈ Icc (min n (X.toNat + Y.toNat + (if E then W.toNat else 0)))
              (min n (X.toNat + Y.toNat + W.toNat)), H ^ p) *
            ∑ q ∈ range (B.toNat + 1), Z ^ q) := by
        rw [← mul_sum, sum_product, sum_mul_sum]
    _ ≤ (C * U ^ n) * ((H ^ (X.toNat + Y.toNat) *
          (if W then (if E then H else 1 + H) else 1)) * (if B then 1 + Z else 1)) := by
        rw [hZs]
        apply mul_le_mul_of_nonneg_left _ hK0
        apply mul_le_mul_of_nonneg_right _ hZnn
        exact hHt.trans hHs.le
    _ = C * U ^ n * (if B then 1 + Z else 1) * (if W then (if E then H else 1 + H) else 1) *
          (if Y then H else 1) * (if X then H else 1) := by
        rw [pow_add, pow_toNat, pow_toNat]
        ring

theorem terminal_bound {I : Type} (S : Finset I) (a h z : I → ℕ) (w : I → ℚ)
    (inj : ∀ i ∈ S, ∀ l ∈ S, a i = a l → h i = h l → z i = z l → i = l)
    (C U H Z : ℚ) (c : 0 ≤ C) (u : 1 ≤ U) (hh : 1 ≤ H) (zz : 1 ≤ Z)
    (cap : ∀ i ∈ S, h i + z i ≤ a i → w i ≤ C * U^(a i) * H^(h i) * Z^(z i))
    (r : Row) (s : State) :
    (∑ i ∈ S, if compatible r s (a i) (h i) (z i) then w i else 0) ≤
      C * U^s.count *
      (if r.last%4 == 0 && s.flags.testBit 0 then 1+Z else 1) *
      (if s.flags.testBit 1 then (if r.last == r.block then H else 1+H) else 1) *
      (if s.flags.testBit 2 then H else 1) *
      (if s.flags.testBit 3 || s.center != 0 then H else 1) :=
  core S a h z w inj C U H Z c u hh zz cap s.count (s.flags.testBit 3 || s.center != 0)
    (s.flags.testBit 2) (s.flags.testBit 1) (r.last == r.block)
    (r.last % 4 == 0 && s.flags.testBit 0) (fun i => compatible r s (a i) (h i) (z i) = true)
    (fun i hi => by
      obtain ⟨h1, h2, h3, h4⟩ := compatible_iff r s (a i) (h i) (z i) hi
      exact ⟨h1, h2, h3, h4⟩)


end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
end
