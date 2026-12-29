/-!
The transport price of one site in the path form.

`EarlyPrices.transport(guard, rows)` in docs/reduction/scripts/Uniform2754WorkerThreeEarlyPrices.py
is a dynamic program over the merged states of `EarlyRates.graph(guard)`. Here
it is the maximum over the paths themselves, as bramcohen-w2's physical side
indexes them: a residue `z` (from 1024 to 1536, or from 512 to 2048 with a
guard), a suffix code below 16 and, with a guard, the choice of the lag-nine
column. At lag `10 + h`, `h < 4`, the column is
`(z + 512 b - [b < 2^h] · 3 · 2^(8+h)) mod 2049` with `b = code mod 2^(h+1)`;
the lag-nine column is `z` or `z - 384 mod 2049`. Lags 14 to 19 take a
separate maximum over all 2049 columns.

`coeff n z` is the Nat form of bramcohen-w2's `Fanout.coeff`: for each of the
eight weight kinds, the sum of `2^(11-d) - 1` over the marker keys `(i, x)`
of that kind whose interval at age `d = n - i - 2` holds `z`.

`coeffFast` computes the same list by wrap count, stepping over `m` with
`x = (y + 2049 m) / 2^d` instead of all keys (`coeffFast_eq`, for all `n`, `z`).

`fast` evaluates Pareto tables in place of the paths: the joint rows and the
forms of each later lag. `Certified F guard` says every path row is at most
some joint row and every later column at most some row of its lag's table; it
is proved in chunks of residues from witness indices (`chunkOk_spec`), with
the rows built by `coeffFast` (`zRows_eq`). From it, `path_le`, `lag_le` and
`transport_le_fast` give the bounds the physical side uses. On Fold's tables the
bound is an equality; the check modules test `fast` against the Python.
-/

namespace Uniform2752InteriorBandTransport

/-- `Fanout.hit`: `z` lies in the interval of key position `x` at age `d`. -/
def hit (d x : Nat) (z : Int) : Bool := decide ((z - 2 ^ d * (1024 + (x : Int))) % 2049 < 2 ^ d)

/-- `Fanout.kind` of the key `(i, x)`, as the index of its weight. -/
def kind (i x : Nat) : Nat := if x = 0 ∨ x = 2 ^ i then 7 - i else min 7 (8 - i)

/-- `Fanout.entry` of the key `(i, x)` at lag `n` and column `z`. -/
def entry (n : Nat) (z : Int) (i x : Nat) : Nat :=
  let d := n - (i + 2)
  if x ≤ 2 ^ i ∧ 1 ≤ d ∧ d ≤ 10 ∧ hit d x z = true then 2 ^ (11 - d) - 1 else 0

def addAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | a :: as, 0, v => (a + v) :: as
  | a :: as, k + 1, v => a :: addAt as k v

/-- `Fanout.coeff n z`, the eight kinds in order; keys with `x > 2^i` have no
entry, so only `x ≤ 2^i` is visited. -/
def coeff (n : Nat) (z : Int) : List Nat :=
  (List.range 8).foldl
    (fun acc i => (List.range (2 ^ i + 1)).foldl (fun acc x => addAt acc (kind i x) (entry n z i x)) acc)
    [0, 0, 0, 0, 0, 0, 0, 0]

theorem eq_of_lt_mem : ∀ {l₁ l₂ : List Nat}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by simpa using (h b).2 (List.mem_cons_self ..)
  | a :: _, [], _, _, h => by simpa using (h a).1 (List.mem_cons_self ..)
  | a :: as, b :: bs, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have ab : a = b := by
      have ha := (h a).1 (List.mem_cons_self ..)
      have hb := (h b).2 (List.mem_cons_self ..)
      rcases List.mem_cons.mp ha with e | ha
      · exact e
      rcases List.mem_cons.mp hb with e | hb
      · exact e.symm
      exact absurd (Nat.lt_trans (h₁.1 b hb) (h₂.1 a ha)) (Nat.lt_irrefl a)
    subst ab
    congr 1
    refine eq_of_lt_mem h₁.2 h₂.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases List.mem_cons.mp ((h x).1 (List.mem_cons_of_mem _ hx)) with e | e
      · exact absurd (e ▸ h₁.1 x hx) (Nat.lt_irrefl _)
      · exact e
    · rcases List.mem_cons.mp ((h x).2 (List.mem_cons_of_mem _ hx)) with e | e
      · exact absurd (e ▸ h₂.1 x hx) (Nat.lt_irrefl _)
      · exact e

theorem foldl_filter {α β : Type} (p : α → Bool) (f : β → α → β) :
    ∀ (l : List α) (acc : β), l.foldl (fun acc x => if p x then f acc x else acc) acc = (l.filter p).foldl f acc
  | [], _ => rfl
  | x :: xs, acc => by
    by_cases h : p x <;> simp [List.filter, h, foldl_filter p f xs]

theorem foldl_congr_mem {α β : Type} (f g : β → α → β) :
    ∀ (l : List α), (∀ x ∈ l, ∀ acc, f acc x = g acc x) → ∀ acc, l.foldl f acc = l.foldl g acc
  | [], _, _ => rfl
  | x :: xs, h, acc => by
    simp only [List.foldl_cons]
    rw [h x (List.mem_cons_self ..)]
    exact foldl_congr_mem f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

theorem addAt_zero : ∀ (l : List Nat) (k : Nat), addAt l k 0 = l
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: as, k + 1 => by simp [addAt, addAt_zero as k]

/-- The residue step: the key `x ≤ X` is hit at age `d` exactly when
`x = (y + 2049 m) / 2^d` with `y = (z + 2^(d-1)) mod 2049`, for some `m` below
the wrap count. -/
theorem hit_char (d x z X : Nat) (d1 : 1 ≤ d) (d10 : d ≤ 10) :
    (x ≤ X ∧ hit d x z = true) ↔
      ∃ m, m < (X * 2 ^ d + 2 ^ d) / 2049 + 1 ∧ ((z + 2 ^ (d - 1)) % 2049 + 2049 * m) / 2 ^ d = x ∧ x ≤ X := by
  simp only [hit, decide_eq_true_eq]
  refine ⟨fun ⟨hx, hr⟩ => ⟨(2 ^ d * x + 2048 - (z + 2 ^ (d - 1)) % 2049) / 2049, ?_, ?_, hx⟩,
    fun ⟨m, hm, he, hx⟩ => ⟨hx, ?_⟩⟩ <;>
  · have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Nat.reducePow, Int.reducePow, Nat.reduceSub] at * ; omega

/-- One weight index of `coeff`, by key position. -/
def slowStep (n : Nat) (z : Int) (acc : List Nat) (i : Nat) : List Nat :=
  (List.range (2 ^ i + 1)).foldl (fun acc x => addAt acc (kind i x) (entry n z i x)) acc

/-- One weight index of `coeff`, by wrap count. -/
def fastStep (n z : Nat) (acc : List Nat) (i : Nat) : List Nat :=
  if 1 ≤ n - (i + 2) ∧ n - (i + 2) ≤ 10 then
    (List.range ((2 ^ (i + (n - (i + 2))) + 2 ^ (n - (i + 2))) / 2049 + 1)).foldl
      (fun acc m =>
        if ((z + 2 ^ (n - (i + 2) - 1)) % 2049 + 2049 * m) / 2 ^ (n - (i + 2)) ≤ 2 ^ i then
          addAt acc (kind i (((z + 2 ^ (n - (i + 2) - 1)) % 2049 + 2049 * m) / 2 ^ (n - (i + 2))))
            (2 ^ (11 - (n - (i + 2))) - 1)
        else acc) acc
  else acc

/-- `coeff` by wrap count: about thirty times fewer kernel steps. -/
def coeffFast (n z : Nat) : List Nat := (List.range 8).foldl (fastStep n z) [0, 0, 0, 0, 0, 0, 0, 0]

theorem foldl_id {α β : Type} : ∀ (l : List α) (acc : β), l.foldl (fun acc _ => acc) acc = acc
  | [], _ => rfl
  | _ :: xs, acc => foldl_id xs acc

theorem step_eq (n z : Nat) (acc : List Nat) (i : Nat) : slowStep n z acc i = fastStep n z acc i := by
  unfold slowStep fastStep
  generalize hd : n - (i + 2) = d
  by_cases hdr : 1 ≤ d ∧ d ≤ 10
  · rw [if_pos hdr]
    have e1 := foldl_congr_mem (fun acc x => addAt acc (kind i x) (entry n z i x))
      (fun acc x => if hit d x z then addAt acc (kind i x) (2 ^ (11 - d) - 1) else acc)
      (List.range (2 ^ i + 1)) (by
        intro x hx acc
        have hx' : x ≤ 2 ^ i := by have := List.mem_range.mp hx; omega
        unfold entry
        simp only [hd]
        by_cases hh : hit d x z = true
        · simp [hh, hx', hdr]
        · simp [hh, addAt_zero]) acc
    rw [e1, foldl_filter]
    have e2 := foldl_filter (fun x => decide (x ≤ 2 ^ i)) (fun acc x => addAt acc (kind i x) (2 ^ (11 - d) - 1))
      ((List.range ((2 ^ (i + d) + 2 ^ d) / 2049 + 1)).map
        fun m => ((z + 2 ^ (d - 1)) % 2049 + 2049 * m) / 2 ^ d) acc
    simp only [List.foldl_map, decide_eq_true_eq] at e2
    rw [e2]
    congr 1
    have hD : 0 < 2 ^ d := Nat.pow_pos (by decide)
    have hle : 2 ^ d ≤ 1024 := by
      have := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hdr.2; simpa using this
    apply eq_of_lt_mem
    · exact List.Pairwise.filter _ List.pairwise_lt_range
    · apply List.Pairwise.filter
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {a b} (hab : a < b) => ?_) List.pairwise_lt_range
      have h1 : ((z + 2 ^ (d - 1)) % 2049 + 2049 * a) / 2 ^ d + 1 =
          ((z + 2 ^ (d - 1)) % 2049 + 2049 * a + 2 ^ d) / 2 ^ d := (Nat.add_div_right _ hD).symm
      have h2 : ((z + 2 ^ (d - 1)) % 2049 + 2049 * a + 2 ^ d) / 2 ^ d ≤
          ((z + 2 ^ (d - 1)) % 2049 + 2049 * b) / 2 ^ d := Nat.div_le_div_right (by omega)
      omega
    · intro x
      have hc := hit_char d x z (2 ^ i) hdr.1 hdr.2
      rw [Nat.pow_add] 
      simp only [List.mem_filter, List.mem_range, List.mem_map, decide_eq_true_eq]
      constructor
      · rintro ⟨hx, hh⟩
        obtain ⟨m, hm, he, hx'⟩ := hc.1 ⟨by omega, hh⟩
        exact ⟨⟨m, hm, he⟩, hx'⟩
      · rintro ⟨⟨m, hm, he⟩, hx'⟩
        have := (hc.2 ⟨m, hm, he, hx'⟩).2
        exact ⟨by omega, this⟩
  · rw [if_neg hdr]
    have e1 := foldl_congr_mem (fun acc x => addAt acc (kind i x) (entry n z i x)) (fun acc _ => acc)
      (List.range (2 ^ i + 1)) (by
        intro x _ acc
        unfold entry
        simp only [hd]
        rw [if_neg (by intro h; exact hdr ⟨h.2.1, h.2.2.1⟩), addAt_zero]) acc
    rw [e1, foldl_id]

theorem coeffFast_eq (n z : Nat) : coeffFast n z = coeff n z := by
  unfold coeffFast coeff
  exact (foldl_congr_mem _ _ _ (fun i _ acc => (step_eq n z acc i).symm) _)

def dot : List Nat → List Nat → Nat
  | x :: xs, y :: ys => x * y + dot xs ys
  | _, _ => 0

def maxdot (rows : List (List Nat)) (a : List Nat) : Nat := rows.foldl (fun m r => max m (dot a r)) 0

/-- The column at lag `10 + h` for the suffix bits `b`, as a natural number:
`(z + 512 b - [b < 2^h] · 3 · 2^(8+h)) mod 2049` (`colB_eq`). -/
def colB (h z b : Nat) : Nat := (z + 512 * b + 6147 - (if b < 2 ^ h then 3 * 2 ^ (8 + h) else 0)) % 2049

theorem colB_eq (h z b : Nat) (hh : h < 4) :
    ((colB h z b : Nat) : Int) = ((z : Int) + 512 * b - (if b < 2 ^ h then 3 * 2 ^ (8 + h) else 0)) % 2049 := by
  unfold colB
  have : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
  · simp only [Nat.reducePow, Nat.reduceAdd, Int.reducePow, Nat.reduceMul]
    split <;> omega

/-- The second lag-nine column, `z - 384 mod 2049` (`alt9_eq`). -/
def alt9 (z : Nat) : Nat := (z + 1665) % 2049

theorem alt9_eq (z : Nat) : ((alt9 z : Nat) : Int) = ((z : Int) - 384) % 2049 := by unfold alt9; omega

/-- The row of a path: with a guard the lag-nine coefficients first, then
lags 10 to 13. -/
def pathRow (guard : Bool) (z code : Nat) (alt : Bool) : List Nat :=
  (if guard then coeff 9 ((if alt then alt9 z else z : Nat) : Int) else []) ++
    (List.range 4).flatMap fun h => coeff (10 + h) ((colB h z (code % 2 ^ (h + 1)) : Nat) : Int)

/-- The residues of the joint key. -/
def residues (guard : Bool) : List Nat :=
  if guard then (List.range 1537).map (512 + ·) else (List.range 513).map (1024 + ·)

def alts (guard : Bool) : List Bool := if guard then [false, true] else [false]

/-- All path rows. -/
def paths (guard : Bool) : List (List Nat) :=
  (residues guard).flatMap fun z => (List.range 16).flatMap fun code =>
    (alts guard).map fun alt => pathRow guard z code alt

/-- The coefficient rows of lag `n` at all 2049 columns. -/
def lagRows (n : Nat) : List (List Nat) := (List.range 2049).map fun c : Nat => coeff n (c : Int)

/-- The selection prices of a site row: its last eight entries. -/
def sel (r : List Nat) : List Nat := r.drop 2

/-- The additive early terms: the direct and outer prices of the short lags. -/
def early (guard : Bool) (rows : List (List Nat)) : Nat :=
  let r0 := rows.getD 0 []
  let r1 := rows.getD 1 []
  let r2 := rows.getD 2 []
  (if guard then 3 * r0.getD 0 0 + 7 * r0.getD 1 0 else 0) + (r1.getD 0 0 + 3 * r1.getD 1 0 + r2.getD 1 0)

/-- The concatenated selection prices of lags 9 (with a guard) to 13. -/
def jointPrices (guard : Bool) (rows : List (List Nat)) : List Nat :=
  (if guard then sel (rows.getD 0 []) else []) ++ (List.range 4).flatMap fun h => sel (rows.getD (h + 1) [])

/-- The reference transport: `rows[n - 9]` is the price row at lag `n`. -/
def transport (guard : Bool) (rows : List (List Nat)) : Nat :=
  early guard rows + maxdot (paths guard) (jointPrices guard rows) +
    (List.range 6).foldl
      (fun s k => s + maxdot (lagRows (14 + k)) (sel (rows.getD (5 + k) [])))
      0

/-- Pareto tables: the joint rows and the forms of lags 14 to 19. -/
structure Fast where
  joint : List (List Nat)
  lags : List (List (List Nat))

/-- The fast transport. -/
def fast (F : Fast) (guard : Bool) (rows : List (List Nat)) : Nat :=
  early guard rows + maxdot F.joint (jointPrices guard rows) +
    (List.range 6).foldl (fun s k => s + maxdot (F.lags.getD k []) (sel (rows.getD (5 + k) []))) 0

def le : List Nat → List Nat → Bool
  | x :: xs, y :: ys => decide (x ≤ y) && le xs ys
  | [], _ => true
  | _ :: _, [] => false

/-- Every row is at most some table row, entry by entry. -/
def dominates (table rows : List (List Nat)) : Bool := rows.all fun r => table.any (le r)

/-- The coefficient tables of one residue at lag `10 + h`, one per suffix `b`. -/
def lagTable (z h : Nat) : List (List Nat) := (List.range (2 ^ (h + 1))).map fun b => coeffFast (10 + h) (colB h z b)

/-- The path rows at the residue `z`, each lag's coefficients computed once. -/
def zRows (guard : Bool) (z : Nat) : List (List Nat) :=
  let c9 := [coeffFast 9 z, coeffFast 9 (alt9 z)]
  let t := [lagTable z 0, lagTable z 1, lagTable z 2, lagTable z 3]
  (List.range 16).flatMap fun code => (alts guard).map fun alt =>
    (if guard then c9.getD (if alt then 1 else 0) [] else []) ++
      (List.range 4).flatMap fun h => (t.getD h []).getD (code % 2 ^ (h + 1)) []

def lagRowsFast (n : Nat) : List (List Nat) := (List.range 2049).map fun c => coeffFast n c

/-- What makes `fast` an upper bound of `transport`: every path row at every
residue is at most some joint row, and every column of lags 14 to 19 at most
some row of that lag's table. The first part is proved in chunks of residues by
`chunkOk_spec`. -/
def Certified (F : Fast) (guard : Bool) : Prop :=
  (∀ z ∈ residues guard, ∀ r ∈ zRows guard z, ∃ p ∈ F.joint, le r p = true) ∧
    ∀ k < 6, dominates (F.lags.getD k []) (lagRowsFast (14 + k)) = true

/-- Each row is at most the table row its witness names. -/
def witnessOk (table : List (List Nat)) : List (List Nat) → List Nat → Bool
  | [], _ => true
  | r :: rs, w :: ws => (match table[w]? with | some p => le r p | none => false) && witnessOk table rs ws
  | _ :: _, [] => false

/-- Residues `lo, lo + 1, ...`, one witness list each. -/
def chunkOk (table : List (List Nat)) (guard : Bool) : Nat → List (List Nat) → Bool
  | _, [] => true
  | lo, w :: ws => witnessOk table (zRows guard lo) w && chunkOk table guard (lo + 1) ws

theorem witnessOk_spec {table : List (List Nat)} :
    ∀ {rows : List (List Nat)} {ws : List Nat}, witnessOk table rows ws = true →
      ∀ r ∈ rows, ∃ p ∈ table, le r p = true
  | [], _, _, r, hr => by simp at hr
  | _ :: _, [], h, _, _ => by simp [witnessOk] at h
  | r :: rs, w :: ws, h, x, hx => by
    simp only [witnessOk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with e | hx
    · subst e
      revert h
      cases hw : table[w]? with
      | none => intro h; simp at h
      | some p => intro h; exact ⟨p, List.mem_of_getElem? hw, h.1⟩
    · exact witnessOk_spec h.2 x hx

theorem chunkOk_spec {table : List (List Nat)} {guard : Bool} :
    ∀ (W : List (List Nat)) (lo : Nat), chunkOk table guard lo W = true →
      ∀ z, lo ≤ z → z < lo + W.length → ∀ r ∈ zRows guard z, ∃ p ∈ table, le r p = true
  | [], _, _, z, h1, h2 => by simp at h2; omega
  | w :: ws, lo, h, z, h1, h2 => by
    simp only [chunkOk, Bool.and_eq_true] at h
    by_cases e : z = lo
    · subst e; exact witnessOk_spec h.1
    · exact chunkOk_spec ws (lo + 1) h.2 z (by omega) (by simp at h2; omega)

theorem mem_residues (guard : Bool) (z : Nat) :
    z ∈ residues guard ↔ (if guard then 512 ≤ z ∧ z < 2049 else 1024 ≤ z ∧ z < 1537) := by
  cases guard <;> simp only [residues, List.mem_map, List.mem_range, Bool.false_eq_true, ↓reduceIte]
  · constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · intro h; exact ⟨z - 1024, by omega, by omega⟩
  · constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · intro h; exact ⟨z - 512, by omega, by omega⟩

theorem getD_map_range {α : Type} (f : Nat → α) (n b : Nat) (d : α) (hb : b < n) :
    ((List.range n).map f).getD b d = f b := by
  simp [List.getD_eq_getElem?_getD, hb]

theorem zRows_eq (guard : Bool) (z : Nat) :
    zRows guard z = (List.range 16).flatMap fun code => (alts guard).map fun alt => pathRow guard z code alt := by
  unfold zRows pathRow
  refine congrArg ((List.range 16).flatMap ·) (funext fun code => ?_)
  refine congrArg (List.map · (alts guard)) (funext fun alt => ?_)
  refine congr (congrArg HAppend.hAppend ?_) ?_
  · cases guard
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · cases alt
      · simp only [↓reduceIte, Bool.false_eq_true, List.getD_cons_zero]; exact coeffFast_eq _ _
      · simp only [↓reduceIte, List.getD_cons_succ, List.getD_cons_zero]; exact coeffFast_eq _ _
  · have r4 : List.range 4 = [0, 1, 2, 3] := rfl
    rw [r4]
    simp only [List.flatMap_cons, List.flatMap_nil, List.getD_cons_zero, List.getD_cons_succ, lagTable]
    rw [getD_map_range _ _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide))),
      getD_map_range _ _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide))),
      getD_map_range _ _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide))),
      getD_map_range _ _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
    simp [coeffFast_eq]

theorem lagRowsFast_eq (n : Nat) : lagRowsFast n = lagRows n := by
  unfold lagRowsFast lagRows
  exact congrArg (List.map · (List.range 2049)) (funext fun c => coeffFast_eq n c)

theorem certified_spec {F : Fast} {guard : Bool} (h : Certified F guard) :
    dominates F.joint (paths guard) = true ∧
      ∀ k < 6, dominates (F.lags.getD k []) (lagRows (14 + k)) = true := by
  refine ⟨?_, fun k hk => lagRowsFast_eq (14 + k) ▸ h.2 k hk⟩
  have e : paths guard = (residues guard).flatMap (zRows guard) := by
    unfold paths; exact congrArg ((residues guard).flatMap ·) (funext fun z => (zRows_eq guard z).symm)
  rw [e]
  simp only [dominates, List.all_eq_true, List.mem_flatMap, List.any_eq_true]
  rintro r ⟨z, hz, hr⟩
  exact h.1 z hz r hr

theorem dot_mono : ∀ (a r p : List Nat), le r p = true → dot a r ≤ dot a p
  | [], _, _, _ => by simp [dot]
  | _ :: _, [], _, _ => by simp [dot]
  | _ :: _, _ :: _, [], h => by simp [le] at h
  | x :: xs, y :: ys, z :: zs, h => by
    simp only [le, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [dot]
    exact Nat.add_le_add (Nat.mul_le_mul_left x h.1) (dot_mono xs ys zs h.2)

theorem le_maxdot {rows : List (List Nat)} {r : List Nat} (a : List Nat) (hr : r ∈ rows) :
    dot a r ≤ maxdot rows a := by
  unfold maxdot
  suffices ∀ (l : List (List Nat)) (m : Nat), r ∈ l → dot a r ≤ l.foldl (fun m r => max m (dot a r)) m by
    exact this rows 0 hr
  have mono : ∀ (l : List (List Nat)) (m : Nat), m ≤ l.foldl (fun m r => max m (dot a r)) m := by
    intro l
    induction l with
    | nil => intro m; exact Nat.le_refl m
    | cons x xs ih => intro m; exact Nat.le_trans (Nat.le_max_left m _) (ih _)
  intro l
  induction l with
  | nil => intro m h; simp at h
  | cons x xs ih =>
    intro m h
    rcases List.mem_cons.mp h with e | h
    · subst e; exact Nat.le_trans (Nat.le_max_right m _) (mono xs _)
    · exact ih _ h

theorem maxdot_le_of_dominates {table rows : List (List Nat)} (h : dominates table rows = true)
    (a : List Nat) : maxdot rows a ≤ maxdot table a := by
  unfold maxdot
  have key : ∀ r ∈ rows, dot a r ≤ maxdot table a := by
    intro r hr
    simp only [dominates, List.all_eq_true, List.any_eq_true] at h
    obtain ⟨p, hp, hle⟩ := h r hr
    exact Nat.le_trans (dot_mono a r p hle) (le_maxdot a hp)
  suffices ∀ (l : List (List Nat)) (m : Nat), m ≤ maxdot table a → (∀ r ∈ l, dot a r ≤ maxdot table a) →
      l.foldl (fun m r => max m (dot a r)) m ≤ maxdot table a by
    exact this rows 0 (Nat.zero_le _) key
  intro l
  induction l with
  | nil => intro m hm _; exact hm
  | cons x xs ih =>
    intro m hm hl
    exact ih _ (Nat.max_le.mpr ⟨hm, hl x (List.mem_cons_self ..)⟩)
      (fun r hr => hl r (List.mem_cons_of_mem _ hr))

/-- The bound the physical side uses: every path row, at every residue, code
and lag-nine choice, is priced at most by the joint table, and every column
of lags 14 to 19 at most by that lag's table. -/
theorem path_le {F : Fast} {guard : Bool} (h : Certified F guard) (a : List Nat)
    {z code : Nat} {alt : Bool} (hz : z ∈ residues guard) (hc : code < 16) (ha : alt ∈ alts guard) :
    dot a (pathRow guard z code alt) ≤ maxdot F.joint a := by
  refine Nat.le_trans (le_maxdot a ?_) (maxdot_le_of_dominates (certified_spec h).1 a)
  simp only [paths, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨z, hz, code, hc, alt, ha, rfl⟩

theorem lag_le {F : Fast} {guard : Bool} (h : Certified F guard) (a : List Nat)
    {k c : Nat} (hk : k < 6) (hc : c < 2049) :
    dot a (coeff (14 + k) c) ≤ maxdot (F.lags.getD k []) a := by
  refine Nat.le_trans (le_maxdot a ?_) (maxdot_le_of_dominates ((certified_spec h).2 k hk) a)
  simp only [lagRows, List.mem_map, List.mem_range]
  exact ⟨c, hc, rfl⟩

theorem foldl_add_le (f g : Nat → Nat) :
    ∀ (l : List Nat), (∀ k ∈ l, f k ≤ g k) → ∀ (s t : Nat), s ≤ t →
      l.foldl (fun s k => s + f k) s ≤ l.foldl (fun s k => s + g k) t
  | [], _, _, _, hst => hst
  | k :: ks, h, s, t, hst =>
    foldl_add_le f g ks (fun j hj => h j (List.mem_cons_of_mem _ hj)) _ _
      (Nat.add_le_add hst (h k (List.mem_cons_self ..)))

theorem transport_le_fast {F : Fast} {guard : Bool} (h : Certified F guard)
    (rows : List (List Nat)) : transport guard rows ≤ fast F guard rows := by
  have h' := certified_spec h
  unfold transport fast
  exact Nat.add_le_add (Nat.add_le_add_left (maxdot_le_of_dominates h'.1 _) _)
    (foldl_add_le _ _ _ (fun k hk => maxdot_le_of_dominates (h'.2 k (List.mem_range.mp hk)) _) 0 0
      (Nat.le_refl 0))

end Uniform2752InteriorBandTransport
