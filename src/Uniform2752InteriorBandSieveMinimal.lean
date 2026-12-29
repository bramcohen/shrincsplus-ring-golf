import Uniform2752InteriorBandSieveRef

/-!
`minimal()` as a dense dynamic program, equal to the reference recursion
`Uniform2752InteriorBandSieveRef.minimal` (`minimal_eq`).

A state's chains are kept as three numbers, one per least age `e`, each the sum
of `2^(72 · idx x)` over its chain keys `x`.
The last age `z1` is fixed by the chain's last arc, so the program runs once
per `z1`, and `idx x = m·129 + g`. Putting an arc in front of every chain adds
`129 + gap` to each index, so it
is one shift; capping the least age at the arc's age adds the numbers of the
larger ages into the smaller (`push`). A count is read back as a 72-bit field:
every state has at most `2^70` chains (`length_le`), and keys stay in the box
`g ≤ 128` (`support`), where `idx` is injective.

`tabsFrom n` holds the three numbers of every state of the last `n` arcs. The
prior ends of an arc's states are `0` and one past the right end of each
earlier arc it can follow (`priors`).
-/

namespace Uniform2752InteriorBandSieveMinimal
open Uniform2752InteriorBandSieveRef

def FW : Nat := 72
def GS : Nat := 129

def idx (x : Key) : Nat := x.1 * GS + x.2.1

def enc (x : Key) : Nat := 2 ^ (FW * idx x)

/-- The sum of `enc` over the keys with last age `zf` and least age `e`. -/
def sumE (zf e : Nat) (L : List Key) : Nat :=
  ((L.filter fun x => x.2.2.2.1 == zf && x.2.2.2.2 == e).map enc).sum

abbrev Tri := Nat × Nat × Nat

def triOf (zf : Nat) (L : List Key) : Tri := (sumE zf 0 L, sumE zf 1 L, sumE zf 2 L)

def tadd (a b : Tri) : Tri := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def tzero : Tri := (0, 0, 0)

/-- Put an arc of age `k` in front, shifting by `s` bits. -/
def push (k s : Nat) (c : Tri) : Tri :=
  if 2 ≤ k then (c.1 <<< s, c.2.1 <<< s, c.2.2 <<< s)
  else if k = 1 then (c.1 <<< s, (c.2.1 + c.2.2) <<< s, 0)
  else ((c.1 + c.2.1 + c.2.2) <<< s, 0, 0)

def shiftOf (last1 j : Nat) : Nat := FW * (GS + (lo j - hiOf last1))

def baseTri (zf last1 : Nat) : Tri := if (baseKey last1).2.2.2.1 = zf then (0, 0, enc (baseKey last1)) else tzero

/-- The prior ends of the states of arc `j`. -/
def priors (j : Nat) : List Nat :=
  0 :: ((List.range j).filter fun l => decide (lo l < lo j) && decide (hi l < hi j)).map (hi · + 1)

abbrev Tab := Nat × Bool × Tri

def lookup (p : Nat) (z : Bool) : List Tab → Tri
  | [] => tzero
  | (p', z', t) :: ts => if p' = p ∧ z' = z then t else lookup p z ts

def childPrior (last1 : Nat) : Nat := if last1 = 0 then 0 else hiOf last1 + 1

/-- The three numbers of state `(last1, p1, z)`, from `later`, the tables of the
arcs from `last1` on. -/
def val (zf : Nat) (later : List (List Tab)) (last1 p1 : Nat) (z : Bool) : Tri :=
  (List.range NA).foldl
    (fun acc j =>
      if ok last1 p1 z j = true then
        tadd acc (push (age j) (shiftOf last1 j)
          (lookup (childPrior last1) (z || age j == 0) (later.getD (j - last1) [])))
      else acc)
    (baseTri zf last1)

def states (zf : Nat) (later : List (List Tab)) (j : Nat) : List Tab :=
  (priors j).flatMap fun p1 => [false, true].map fun z => (p1, z, val zf later (j + 1) p1 z)

/-- The tables of the last `n` arcs, arc `NA - n` first. -/
def tabsFrom (zf : Nat) : Nat → List (List Tab)
  | 0 => []
  | n + 1 => states zf (tabsFrom zf n) (NA - (n + 1)) :: tabsFrom zf n

/-- The root numbers of the chains whose first age plus one is `a1`. -/
def rootTri (zf a1 : Nat) : Tri :=
  let T := tabsFrom zf NA
  (List.range NA).foldl
    (fun acc j =>
      if ok 0 0 false j = true ∧ (if lo j = 0 then age j + 1 else 0) = a1 then
        tadd acc (push (age j) (shiftOf 0 j) (lookup 0 (age j == 0) (T.getD j [])))
      else acc)
    (if a1 = 0 then baseTri zf 0 else tzero)

def pick (e : Nat) (t : Tri) : Nat := if e = 0 then t.1 else if e = 1 then t.2.1 else t.2.2

/-- The dense count of a key. -/
def count (m g a1 z1 e : Nat) : Nat :=
  if g < GS ∧ e ≤ 2 then (pick e (rootTri z1 a1) >>> (FW * idx (m, g, a1, z1, e))) % 2 ^ FW else 0

/-! ## The reference recursion: support and size -/

theorem hi_le (j : Nat) : hi j ≤ width := by
  by_cases hj : j < NA
  · exact (arc_bounds j hj).2.1
  · have : arcs.length ≤ j := by rw [arcs_length]; omega
    simp only [hi, arcAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none this, Option.getD_none]
    decide

theorem lo_lt_hi {j : Nat} (hj : j < NA) : lo j < hi j := (arc_bounds j hj).1

theorem hiOf_succ (j : Nat) : hiOf (j + 1) = hi j := by simp [hiOf]

theorem hiOf_le (l : Nat) : hiOf l ≤ width := by
  unfold hiOf; split
  · decide
  · exact hi_le _

theorem ok_spec {l p : Nat} {z : Bool} {j : Nat} (h : ok l p z j = true) :
    l ≤ j ∧ max (loOf1 l) p < lo j + 1 ∧ hiOf l < hi j := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem mem_minList {l p : Nat} {z : Bool} {x : Key} (h : x ∈ minList l p z) :
    x = baseKey l ∨ ∃ j, j < NA ∧ ok l p z j = true ∧
      ∃ y ∈ minList (j + 1) (if l = 0 then 0 else hiOf l + 1) (z || age j == 0), x = stepKey l j y := by
  rw [minList_eq] at h
  simp only [List.mem_cons, List.mem_flatMap, List.mem_range] at h
  rcases h with h | ⟨j, hj, hx⟩
  · exact Or.inl h
  · right
    by_cases hok : ok l p z j = true
    · rw [if_pos hok, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨j, hj, hok, y, hy, rfl⟩
    · rw [if_neg hok] at hx
      simp at hx

/-- Every chain key has least age at most 2 and total gap at most `128 - hiOf l`. -/
theorem support : ∀ n l, NA + 1 - l = n → ∀ p z, ∀ x ∈ minList l p z,
    x.2.2.2.2 ≤ 2 ∧ x.2.1 ≤ width - hiOf l := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l hn p z x hx
    rcases mem_minList hx with rfl | ⟨j, hj, hok, y, hy, rfl⟩
    · simp [baseKey]
    · obtain ⟨h1, _, h3⟩ := ok_spec hok
      have hy' := ih (NA + 1 - (j + 1)) (by omega) (j + 1) rfl _ _ y hy
      rw [hiOf_succ] at hy'
      have := lo_lt_hi hj
      have := hi_le j
      simp only [stepKey]
      constructor
      · exact Nat.le_trans (Nat.min_le_left _ _) hy'.1
      · omega

theorem sum_map_le (l : List Nat) (f g : Nat → Nat) (h : ∀ j ∈ l, f j ≤ g j) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h j (List.mem_cons_self ..)
    have := ih (fun j' hj' => h j' (List.mem_cons_of_mem _ hj'))
    omega

theorem geom : ∀ l < NA + 1,
    ((List.range NA).map fun j => if l ≤ j then 2 ^ (NA - j) else 0).sum + 1 ≤ 2 ^ (NA + 1 - l) := by
  decide +kernel

/-- At most `2^(70 - l)` chains continue from arc `l`. -/
theorem length_le : ∀ n l, NA + 1 - l = n → l ≤ NA → ∀ p z, (minList l p z).length ≤ 2 ^ (NA + 1 - l) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l hn hl p z
    rw [minList_eq, List.length_cons, List.length_flatMap]
    have := geom l (by omega)
    have : ((List.range NA).map fun j => (if ok l p z j = true then
        (minList (j + 1) (if l = 0 then 0 else hiOf l + 1) (z || age j == 0)).map (stepKey l j)
        else []).length).sum ≤ ((List.range NA).map fun j => if l ≤ j then 2 ^ (NA - j) else 0).sum := by
      apply sum_map_le
      intro j hj
      have hj := List.mem_range.mp hj
      by_cases hok : ok l p z j = true
      · have h1 := (ok_spec hok).1
        rw [if_pos hok, List.length_map, if_pos h1]
        have := ih (NA + 1 - (j + 1)) (by omega) (j + 1) rfl (by omega)
          (if l = 0 then 0 else hiOf l + 1) (z || age j == 0)
        simpa using this
      · rw [if_neg hok]
        simp
    omega

/-! ## The dense program -/

theorem tadd_assoc (a b c : Tri) : tadd (tadd a b) c = tadd a (tadd b c) := by
  simp only [tadd, Nat.add_assoc]

theorem tadd_zero (a : Tri) : tadd a tzero = a := by simp [tadd, tzero]

theorem zero_tadd (a : Tri) : tadd tzero a = a := by simp [tadd, tzero]

theorem triOf_nil (zf : Nat) : triOf zf [] = tzero := by simp [triOf, sumE, tzero]

theorem triOf_append (zf : Nat) (A B : List Key) : triOf zf (A ++ B) = tadd (triOf zf A) (triOf zf B) := by
  simp [triOf, sumE, tadd, List.filter_append, List.sum_append]

theorem triOf_cons (zf : Nat) (x : Key) (L : List Key) : triOf zf (x :: L) = tadd (triOf zf [x]) (triOf zf L) :=
  triOf_append zf [x] L

theorem baseTri_eq (zf l : Nat) : baseTri zf l = triOf zf [baseKey l] := by
  unfold baseTri
  split
  · rename_i h
    subst h
    simp [triOf, sumE, baseKey]
  · rename_i h
    simp only [triOf, sumE, List.filter_cons, List.filter_nil]
    simp [h, tzero]

theorem foldl_tri (zf : Nat) (c : Nat → Prop) [DecidablePred c] (g : Nat → Tri) (F : Nat → List Key) :
    ∀ (l : List Nat) (acc : Tri), (∀ j ∈ l, (if c j then g j else tzero) = triOf zf (F j)) →
    l.foldl (fun acc j => if c j then tadd acc (g j) else acc) acc = tadd acc (triOf zf (l.flatMap F)) := by
  intro l
  induction l with
  | nil => intro acc _; simp [triOf_nil, tadd_zero]
  | cons j l ih =>
    intro acc h
    simp only [List.foldl_cons, List.flatMap_cons, triOf_append]
    rw [ih _ (fun j' hj' => h j' (List.mem_cons_of_mem _ hj'))]
    have hj := h j (List.mem_cons_self ..)
    by_cases hc : c j
    · rw [if_pos hc] at hj ⊢
      rw [hj, tadd_assoc]
    · rw [if_neg hc] at hj ⊢
      rw [← hj, zero_tadd]

theorem push_tadd (k s : Nat) (a b : Tri) : push k s (tadd a b) = tadd (push k s a) (push k s b) := by
  unfold push tadd
  split
  · simp [Nat.shiftLeft_eq, Nat.add_mul]
  · split
    · simp only [Nat.shiftLeft_eq, Nat.add_mul, Prod.mk.injEq, Nat.add_zero, true_and, and_true]
      ac_rfl
    · simp only [Nat.shiftLeft_eq, Nat.add_mul, Prod.mk.injEq, Nat.add_zero, true_and, and_true]
      ac_rfl

theorem push_zero (k s : Nat) : push k s tzero = tzero := by
  unfold push tzero; split
  · simp
  · split <;> simp

theorem enc_step (l j : Nat) (x : Key) : enc (stepKey l j x) = enc x * 2 ^ shiftOf l j := by
  obtain ⟨m, g, a, zz, e⟩ := x
  simp only [enc, idx, stepKey, shiftOf, GS, FW, ← Nat.pow_add]
  congr 1
  omega

theorem push_single (zf l j : Nat) (x : Key) (hx : x.2.2.2.2 ≤ 2) :
    triOf zf [stepKey l j x] = push (age j) (shiftOf l j) (triOf zf [x]) := by
  have he := enc_step l j x
  obtain ⟨m, g, a, zz, e⟩ := x
  simp only at hx
  simp only [stepKey] at he ⊢
  simp only [triOf, sumE, List.filter_cons, List.filter_nil, push, Nat.shiftLeft_eq]
  generalize age j = k at *
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl <;>
  rcases k with _ | _ | k' <;>
  by_cases hz : zz = zf <;>
  simp_all [Nat.min_def]

theorem push_map (zf l j : Nat) : ∀ L : List Key, (∀ x ∈ L, x.2.2.2.2 ≤ 2) →
    triOf zf (L.map (stepKey l j)) = push (age j) (shiftOf l j) (triOf zf L) := by
  intro L
  induction L with
  | nil => intro _; simp [triOf_nil, push_zero]
  | cons x L ih =>
    intro h
    rw [List.map_cons, triOf_cons, triOf_cons zf x, push_tadd,
      push_single zf l j x (h x (List.mem_cons_self ..)), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- A table holds the right numbers for every state it lists. -/
def TabOK (zf j : Nat) (tab : List Tab) : Prop :=
  (∀ x ∈ tab, x.2.2 = triOf zf (minList (j + 1) x.1 x.2.1)) ∧
  ∀ p ∈ priors j, ∀ z : Bool, ∃ x ∈ tab, x.1 = p ∧ x.2.1 = z

theorem lookup_ok (zf j p : Nat) (z : Bool) : ∀ tab : List Tab,
    (∀ x ∈ tab, x.2.2 = triOf zf (minList (j + 1) x.1 x.2.1)) → (∃ x ∈ tab, x.1 = p ∧ x.2.1 = z) →
    lookup p z tab = triOf zf (minList (j + 1) p z) := by
  intro tab
  induction tab with
  | nil => intro _ h; simp at h
  | cons y ys ih =>
    intro h1 h2
    obtain ⟨p', z', t⟩ := y
    simp only [lookup]
    split
    · rename_i hpz
      obtain ⟨rfl, rfl⟩ := hpz
      exact h1 _ (List.mem_cons_self ..)
    · rename_i hpz
      apply ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      obtain ⟨x, hx, hx1, hx2⟩ := h2
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd ⟨hx1, hx2⟩ hpz
      · exact ⟨x, hx, hx1, hx2⟩

theorem childPrior_mem {l p : Nat} {z : Bool} {j : Nat} (h : ok l p z j = true) : childPrior l ∈ priors j := by
  obtain ⟨h1, h2, h3⟩ := ok_spec h
  unfold childPrior priors
  by_cases hl : l = 0
  · simp [hl]
  · rw [if_neg hl]
    simp only [List.mem_cons, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    right
    refine ⟨l - 1, ⟨by omega, ?_, ?_⟩, ?_⟩
    · simp only [loOf1, if_neg hl] at h2; omega
    · simp only [hiOf, if_neg hl] at h3; exact h3
    · simp [hiOf, hl]

theorem val_ok (zf : Nat) (later : List (List Tab)) (l p : Nat) (z : Bool)
    (h : ∀ j, l ≤ j → j < NA → TabOK zf j (later.getD (j - l) [])) :
    val zf later l p z = triOf zf (minList l p z) := by
  rw [minList_eq, triOf_cons, ← baseTri_eq]
  unfold val
  apply foldl_tri
  intro j hj
  have hj := List.mem_range.mp hj
  by_cases hok : ok l p z j = true
  · rw [if_pos hok, if_pos hok]
    have hl := (ok_spec hok).1
    have hT := h j hl hj
    rw [lookup_ok zf j _ _ _ hT.1 (hT.2 _ (childPrior_mem hok) _)]
    unfold childPrior
    rw [push_map]
    intro x hx
    exact (support _ _ rfl _ _ x hx).1
  · rw [if_neg hok, if_neg hok, triOf_nil]

theorem states_ok (zf : Nat) (later : List (List Tab)) (j : Nat)
    (h : ∀ j', j + 1 ≤ j' → j' < NA → TabOK zf j' (later.getD (j' - (j + 1)) [])) :
    TabOK zf j (states zf later j) := by
  constructor
  · intro x hx
    simp only [states, List.mem_flatMap, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at hx
    obtain ⟨p1, _, z, _, rfl⟩ := hx
    exact val_ok zf later (j + 1) p1 z h
  · intro p hp z
    refine ⟨(p, z, val zf later (j + 1) p z), ?_, rfl, rfl⟩
    simp only [states, List.mem_flatMap, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false]
    exact ⟨p, hp, z, by cases z <;> simp, rfl⟩

theorem length_tabsFrom (zf : Nat) : ∀ n, (tabsFrom zf n).length = n
  | 0 => rfl
  | n + 1 => by simp [tabsFrom, length_tabsFrom zf n]

theorem tabs_ok (zf : Nat) : ∀ n, n ≤ NA → ∀ i < n, TabOK zf (NA - n + i) ((tabsFrom zf n).getD i []) := by
  intro n
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro hn i hi
    cases i with
    | zero =>
      simp only [tabsFrom, List.getD_cons_zero, Nat.add_zero]
      apply states_ok
      intro j' h1 h2
      have := ih (by omega) (j' - (NA - n)) (by omega)
      have e1 : NA - n + (j' - (NA - n)) = j' := by omega
      have e2 : j' - (NA - (n + 1) + 1) = j' - (NA - n) := by omega
      rw [e1] at this
      rw [e2]
      exact this
    | succ i =>
      simp only [tabsFrom, List.getD_cons_succ]
      have := ih (by omega) i (by omega)
      have e1 : NA - (n + 1) + (i + 1) = NA - n + i := by omega
      rw [e1]
      exact this

theorem filter_step (l j a1 : Nat) (L : List Key) :
    (L.map (stepKey l j)).filter (fun x => x.2.2.1 == a1) =
      if (if lo j = 0 then age j + 1 else 0) = a1 then L.map (stepKey l j) else [] := by
  induction L with
  | nil => simp
  | cons y L ih =>
    rw [List.map_cons, List.filter_cons, ih]
    by_cases h : (if lo j = 0 then age j + 1 else 0) = a1
    · simp only [stepKey, h, beq_self_eq_true, if_true]
    · have : ((if lo j = 0 then age j + 1 else 0) == a1) = false := by simpa using h
      simp only [stepKey, this, h, if_false]
      rfl

/-- The root numbers are those of the root chains with first age `a1`. -/
theorem rootTri_eq (zf a1 : Nat) :
    rootTri zf a1 = triOf zf ((minList 0 0 false).filter fun x => x.2.2.1 == a1) := by
  rw [minList_eq, List.filter_cons, List.filter_flatMap]
  have hb : (if ((baseKey 0).2.2.1 == a1) = true then [baseKey 0] else ([] : List Key)) =
      if a1 = 0 then [baseKey 0] else [] := by
    by_cases h : a1 = 0
    · subst h; simp [baseKey]
    · have h' : ¬ 0 = a1 := fun e => h e.symm
      simp [baseKey, h, h']
  have hc : ∀ (b : Bool) (L : List Key), (if b = true then baseKey 0 :: L else L) =
      (if b = true then [baseKey 0] else []) ++ L := by
    intro b L; cases b <;> rfl
  rw [hc, triOf_append, hb]
  have h0 : triOf zf (if a1 = 0 then [baseKey 0] else []) = if a1 = 0 then baseTri zf 0 else tzero := by
    split
    · rw [baseTri_eq]
    · rw [triOf_nil]
  rw [h0]
  unfold rootTri
  apply foldl_tri
  intro j hj
  have hj := List.mem_range.mp hj
  have hT := tabs_ok zf NA (Nat.le_refl _) j hj
  rw [Nat.sub_self, Nat.zero_add] at hT
  by_cases hok : ok 0 0 false j = true
  · rw [if_pos hok, filter_step]
    by_cases ha : (if lo j = 0 then age j + 1 else 0) = a1
    · rw [if_pos ⟨hok, ha⟩, if_pos ha]
      have hc := childPrior_mem hok
      unfold childPrior at hc
      rw [if_pos rfl] at hc
      rw [lookup_ok zf j _ _ _ hT.1 (hT.2 _ hc _)]
      rw [push_map]
      · simp
      · intro x hx
        exact (support _ _ rfl _ _ x hx).1
    · rw [if_neg (fun h => ha h.2), if_neg ha, triOf_nil]
  · rw [if_neg (fun h => hok h.1), if_neg hok, List.filter_nil, triOf_nil]

/-! ## Reading a count back -/

theorem decomp (t : Nat) : ∀ I : List Nat, ∃ lo hi,
    (I.map fun i => 2 ^ (FW * i)).sum = lo + 2 ^ (FW * t) * (I.count t + 2 ^ FW * hi) ∧
    lo * 2 ^ FW ≤ I.length * 2 ^ (FW * t)
  | [] => ⟨0, 0, by simp, by simp⟩
  | i :: I => by
    obtain ⟨lo, hi, h1, h2⟩ := decomp t I
    simp only [List.map_cons, List.sum_cons, List.count_cons, List.length_cons, Nat.succ_mul]
    rcases Nat.lt_trichotomy i t with hit | rfl | hit
    · refine ⟨lo + 2 ^ (FW * i), hi, ?_, ?_⟩
      · have : (i == t) = false := by simp; omega
        rw [h1, this]
        simp only [if_false, Bool.false_eq_true, Nat.add_zero]
        ac_rfl
      · have : 2 ^ (FW * i) * 2 ^ FW ≤ 2 ^ (FW * t) := by
          rw [← Nat.pow_add]
          exact Nat.pow_le_pow_right (by decide) (by simp only [FW]; omega)
        rw [Nat.add_mul]
        exact Nat.add_le_add h2 this
    · refine ⟨lo, hi, ?_, ?_⟩
      · simp only [beq_self_eq_true, if_true]
        rw [h1]
        simp only [Nat.mul_add, Nat.mul_one]
        ac_rfl
      · exact Nat.le_trans h2 (Nat.le_add_right _ _)
    · refine ⟨lo, hi + 2 ^ (FW * (i - t - 1)), ?_, ?_⟩
      · have : (i == t) = false := by simp; omega
        rw [h1, this]
        simp only [if_false, Bool.false_eq_true, Nat.add_zero]
        have hp : 2 ^ (FW * i) = 2 ^ (FW * t) * (2 ^ FW * 2 ^ (FW * (i - t - 1))) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
          congr 1
          simp only [FW]
          omega
        rw [hp]
        simp only [Nat.mul_add]
        ac_rfl
      · exact Nat.le_trans h2 (Nat.le_add_right _ _)

theorem digit (t : Nat) (I : List Nat) (hI : I.length < 2 ^ FW) :
    ((I.map fun i => 2 ^ (FW * i)).sum >>> (FW * t)) % 2 ^ FW = I.count t := by
  obtain ⟨lo, hi, h1, h2⟩ := decomp t I
  have hR : 0 < 2 ^ (FW * t) := Nat.pow_pos (by decide)
  have hlo : lo < 2 ^ (FW * t) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ FW)
    calc lo * 2 ^ FW ≤ I.length * 2 ^ (FW * t) := h2
      _ < 2 ^ FW * 2 ^ (FW * t) := Nat.mul_lt_mul_of_pos_right hI hR
      _ = 2 ^ (FW * t) * 2 ^ FW := Nat.mul_comm _ _
  rw [h1, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt hlo, Nat.zero_add,
    Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt List.count_le_length hI)

theorem count_idx (k : Key) (hk : k.2.1 < GS) : ∀ L : List Key, (∀ x ∈ L, x.2.1 < GS ∧ x.2.2 = k.2.2) →
    (L.map idx).count (idx k) = L.count k := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons y L ih =>
    intro h
    obtain ⟨hy1, hy2⟩ := h y (List.mem_cons_self ..)
    have hiff : (idx y == idx k) = (y == k) := by
      obtain ⟨m', g', r'⟩ := y
      obtain ⟨m, g, r⟩ := k
      simp only at hy1 hy2 hk
      subst hy2
      simp only [idx, GS] at hk hy1 ⊢
      by_cases h : m' = m ∧ g' = g
      · obtain ⟨rfl, rfl⟩ := h
        simp
      · have h1 : (m' * 129 + g' == m * 129 + g) = false := by simp; omega
        have h2 : ((m', g', r') == (m, g, r')) = false := by simp; omega
        rw [h1, h2]
    rw [List.map_cons, List.count_cons, List.count_cons, hiff, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem pick_triOf (zf e : Nat) (he : e ≤ 2) (L : List Key) : pick e (triOf zf L) = sumE zf e L := by
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl <;> rfl

/-- The dense count is `minimal()`. -/
theorem minimal_eq (m g a1 z1 e : Nat) : count m g a1 z1 e = minimal m g a1 z1 e := by
  unfold count minimal
  have hsup := support _ 0 rfl 0 false
  split
  · rename_i hge
    rw [rootTri_eq, pick_triOf _ _ hge.2, sumE]
    rw [show ((List.filter (fun x => x.2.2.2.1 == z1 && x.2.2.2.2 == e)
        ((minList 0 0 false).filter fun x => x.2.2.1 == a1)).map enc) =
        ((List.filter (fun x => x.2.2.2.1 == z1 && x.2.2.2.2 == e)
        ((minList 0 0 false).filter fun x => x.2.2.1 == a1)).map idx).map (fun i => 2 ^ (FW * i)) by
      rw [List.map_map]; rfl]
    have hlen : (minList 0 0 false).length ≤ 2 ^ 70 := length_le _ 0 rfl (by decide) 0 false
    rw [digit]
    · rw [count_idx (m, g, a1, z1, e) hge.1]
      · rw [List.count_filter (by simp), List.count_filter (by simp)]
      · intro x hx
        simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hx
        obtain ⟨⟨hx, h1⟩, h2, h3⟩ := hx
        have := hsup x hx
        simp only [hiOf, if_pos rfl, width, GS] at this ⊢
        refine ⟨by omega, ?_⟩
        obtain ⟨_, _, a, zz, ee⟩ := x
        simp only at h1 h2 h3 ⊢
        rw [h1, h2, h3]
    · rw [List.length_map]
      have h1 := List.length_filter_le (fun x : Key => x.2.2.2.1 == z1 && x.2.2.2.2 == e)
        ((minList 0 0 false).filter fun x => x.2.2.1 == a1)
      have h2 := List.length_filter_le (fun x : Key => x.2.2.1 == a1) (minList 0 0 false)
      have : 2 ^ 70 < 2 ^ FW := by decide
      omega
  · rename_i hge
    symm
    apply List.count_eq_zero.mpr
    intro hx
    have := hsup _ hx
    simp only [hiOf, if_pos rfl, width, GS] at this hge
    omega

end Uniform2752InteriorBandSieveMinimal
