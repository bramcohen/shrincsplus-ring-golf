import Uniform2754IncompleteCap
/-!
The refined site counts of the Incomplete rows (judeallred-f1, CH40b).

A transcription of `pack_join_loss.py`: `feasible`, `sweep` and `tighter`, over the transcribed
`IncompleteCap.total` and `IncompleteCap.cap`.  In the source, `sweep(q)` returns per level `t` a
count `u[t]` that sharpens `total(q, t)` and a second count `d[t]`, found by a downward search over
`n` with a bisection in a second argument, and `tighter(q, t, w)` sharpens `cap(q, t, w)` by `u[t]`
and by halving from the next level.  The rows of the Incomplete line read them through
`pack_join_phase.py` and `pack_join_incomp.py`.

* `levels q n` lists the levels `45 - n, …, 45`, each with `u`, `d` and the row `c[t, 2^j]`,
  `j = 0, …, 11`, that the search carries.
* `sweepU q t`, `sweepD q t` and `tighter q t w` are the source's `sweep(q)[0][t]`, `sweep(q)[1][t]`
  and `tighter(q, t, w)` for `1 ≤ t ≤ 45`.

Only the arithmetic is transcribed.  The kernel checks of `IncompletePhaseLossData` compare these
functions with values computed by the source script.  What the counts bound in the process is the
source's claim, the named input `SweepIsCount`; it is not proved here.
-/
namespace Uniform2754.IncompletePhaseLoss

open IncompleteCap

/-- A level of the search: `u[t]`, `d[t]` and the row `c[t, 2^j]`, `j = 0, …, 11`. -/
structure Lvl where
  u : ℕ
  d : ℕ
  c : List ℕ

/-- The terminal coverage term of `feasible`: `k`, the remaining count `e`, the value `v`, and the
parts still to visit. -/
def termGo (q h : ℕ) (cs : List ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ
  | _, _, v, [] => v
  | k, e, v, g :: ps =>
    if h ≤ q * g then v
    else termGo q h cs (k + 1) (e - min e (cs.getD (10 - k) 0)) (v + min e (cs.getD (10 - k) 0) * (h - q * g)) ps

/-- The loop of `feasible` from span `i`, with the running `B` and the parts so far; one later
level per span. -/
def feasGo (n r q : ℕ) : ℕ → ℕ → List ℕ → List Lvl → Bool
  | _, _, _, [] => true
  | i, B, parts, L :: rest =>
    if 11 < i then true
    else
      let h := min n (min (2 ^ i) ((2 ^ i * (n + q) + 2048 * r) / 2049))
      if 2 * B + q * h + L.u * h < n * 2 ^ i then false
      else if i = 11 ∧
          2 * B + q * h + termGo q h L.c 0 (L.u - 2) (min 2 L.u * h) (parts ++ [h]) < n * 2 ^ i then false
      else feasGo n r q (i + 1) (2 * B + q * h) (parts ++ [h]) rest

/-- The source's `feasible(n, r, q, u, t, c)`; `later` lists the levels `t + 1, t + 2, …`. -/
def feasible (n r q : ℕ) (later : List Lvl) : Bool := feasGo n r q 1 0 [] later

/-- The bisection: the least feasible `r` in `[lo, hi]`, given that `hi` is feasible. -/
def bisect (n q : ℕ) (later : List Lvl) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if hi ≤ lo then hi
    else if feasible n ((hi + lo - 1) / 2) q later then bisect n q later fuel lo ((hi + lo - 1) / 2)
    else bisect n q later fuel ((hi + lo - 1) / 2 + 1) hi

/-- The downward search over `n`, carrying `(u, d)`. -/
def search (q : ℕ) (later : List Lvl) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, u, d => (u, d)
  | n + 1, u, d =>
    if n + 1 + q ≤ d then (u, d)
    else if feasible (n + 1) (min (n + 1 + q) (2049 - (n + 1))) q later then
      search q later n (max u (n + 1))
        (max d (n + 1 + q - bisect (n + 1) q later (min (n + 1 + q) (2049 - (n + 1)) + 1) 0
          (min (n + 1 + q) (2049 - (n + 1)))))
    else search q later n u d

/-- The row `c[t, 2^j]`, `j = 0, …, 11`, from `u[t]` and the row of the next level. -/
def crow (q t u : ℕ) (next : List ℕ) : List ℕ :=
  (List.range 11).map (fun j => min (cap q t (2 ^ j)) (min u ((q + next.getD (j + 1) 0) / 2))) ++ [u]

/-- The level `t` from the later levels `t + 1, t + 2, …`. -/
def stepLvl (q t : ℕ) (later : List Lvl) : Lvl :=
  ⟨(search q later (min 2049 (min (total q t) ((later.headD ⟨0, 0, []⟩).d))) 0 0).1,
    (search q later (min 2049 (min (total q t) ((later.headD ⟨0, 0, []⟩).d))) 0 0).2,
    crow q t (search q later (min 2049 (min (total q t) ((later.headD ⟨0, 0, []⟩).d))) 0 0).1
      ((later.headD ⟨0, 0, []⟩).c)⟩

/-- The levels `45 - n, …, 45`, in that order. -/
def levels (q : ℕ) : ℕ → List Lvl
  | 0 => [⟨2 * q, 3 * q, (List.range 12).map fun j => cap q 45 (2 ^ j)⟩]
  | n + 1 => stepLvl q (44 - n) (levels q n) :: levels q n

/-- `k` further levels on top of the levels `45 - n, …, 45`. -/
def ext (q : ℕ) : ℕ → ℕ → List Lvl → List Lvl
  | 0, _, L => L
  | k + 1, n, L => ext q k (n + 1) (stepLvl q (44 - n) L :: L)

theorem ext_levels (q k n : ℕ) : ext q k n (levels q n) = levels q (n + k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    show ext q k (n + 1) (stepLvl q (44 - n) (levels q n) :: levels q n) = levels q (n + (k + 1))
    rw [show n + (k + 1) = (n + 1) + k by omega, ← ih (n + 1)]
    rfl

theorem levels_drop (q n k : ℕ) : (levels q (n + k)).drop k = levels q n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (stepLvl q (44 - (n + k)) (levels q (n + k)) :: levels q (n + k)).drop (k + 1) = levels q n
    rw [List.drop_succ_cons, ih]

/-- A level as a list of numbers: `u`, `d`, then the row. -/
def enc (L : Lvl) : List ℕ := L.u :: L.d :: L.c

/-- A level from such a list. -/
def dec (l : List ℕ) : Lvl := ⟨l.getD 0 0, l.getD 1 0, l.drop 2⟩

theorem dec_enc (L : Lvl) : dec (enc L) = L := rfl

theorem map_dec_enc (Ls : List Lvl) : (Ls.map enc).map dec = Ls := by
  rw [List.map_map]
  exact (List.map_congr_left fun L _ => dec_enc L).trans (List.map_id Ls)

/-- The source's `sweep(q)[0][t]`, for `1 ≤ t ≤ 45`. -/
def sweepU (q t : ℕ) : ℕ := ((levels q (45 - t)).headD ⟨0, 0, []⟩).u

/-- The source's `sweep(q)[1][t]`, for `1 ≤ t ≤ 45`. -/
def sweepD (q t : ℕ) : ℕ := ((levels q (45 - t)).headD ⟨0, 0, []⟩).d

/-- The source's `tighter(q, t, w)` at distance `d = 45 - t` from the last level, given `u` by
level (`us` lists `u[t], u[t + 1], …`). -/
def tightD (q : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ
  | 0, t, w, _ => cap q t w
  | d + 1, t, w, us =>
    if 2 * w ≤ 2049 then min (min (cap q t w) (us.headD 0)) ((q + tightD q d (t + 1) (2 * w) us.tail) / 2)
    else min (cap q t w) (us.headD 0)

/-- The source's `tighter(q, t, w)`, for `1 ≤ t ≤ 45`. -/
def tighter (q t w : ℕ) : ℕ := tightD q (45 - t) t w ((levels q (45 - t)).map Lvl.u)

/-- One chunk of a stored table of levels: `k` levels on top of the stored levels `45 - n, …, 45`
reproduce the stored levels `45 - n - k, …, 45`.  `T` lists the levels `1, …, 45`. -/
def chunkOk (q : ℕ) (T : List (List ℕ)) (n k : ℕ) : Bool :=
  decide ((ext q k n ((T.drop (44 - n)).map dec)).map enc = T.drop (44 - n - k))

/-- The stored level 45. -/
def baseOk (q : ℕ) (T : List (List ℕ)) : Bool := decide ((levels q 0).map enc = T.drop 44)

/-- **A stored table of levels is the search**, from its base and four chunks of eleven levels. -/
theorem levels_tab (q : ℕ) (T : List (List ℕ)) (h0 : baseOk q T = true) (h1 : chunkOk q T 0 11 = true)
    (h2 : chunkOk q T 11 11 = true) (h3 : chunkOk q T 22 11 = true) (h4 : chunkOk q T 33 11 = true) :
    (levels q 44).map enc = T := by
  have step : ∀ n, (levels q n).map enc = T.drop (44 - n) → chunkOk q T n 11 = true →
      (levels q (n + 11)).map enc = T.drop (44 - n - 11) := by
    intro n hn hc
    have e : levels q n = (T.drop (44 - n)).map dec := by rw [← hn, map_dec_enc]
    rw [← ext_levels q 11 n, e]
    exact of_decide_eq_true hc
  have a0 : (levels q 0).map enc = T.drop (44 - 0) := of_decide_eq_true h0
  have a1 := step 0 a0 h1
  have a2 := step 11 a1 h2
  have a3 := step 22 a2 h3
  have a4 := step 33 a3 h4
  simpa using a4

/-- `sweep(q)[0][t]` read from a stored table of levels. -/
theorem sweepU_tab (q : ℕ) (T : List (List ℕ)) (hT : (levels q 44).map enc = T) (t : ℕ) (h1 : 1 ≤ t)
    (h45 : t ≤ 45) : sweepU q t = (T.getD (t - 1) []).getD 0 0 := by
  unfold sweepU
  rw [← levels_drop q (45 - t) (t - 1), show 45 - t + (t - 1) = 44 by omega, ← hT]
  have hl : ∀ n, (levels q n).length = n + 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => show (stepLvl q (44 - n) (levels q n) :: levels q n).length = n + 1 + 1; rw [List.length_cons, ih]
  have hlt : t - 1 < (levels q 44).length := by rw [hl]; omega
  rw [List.drop_eq_getElem_cons hlt]
  simp [enc, hlt]

/-- The values of `tighter` at level `t` (widths `2^0, …, 2^11`, then 3, 100, 777, 1500) from a
stored table of levels. -/
def tightRow (q : ℕ) (T : List (List ℕ)) (t : ℕ) : List ℕ :=
  ((List.range 12).map (fun j => 2 ^ j) ++ [3, 100, 777, 1500]).map fun w =>
    tightD q (45 - t) t w ((T.drop (t - 1)).map fun (l : List ℕ) => l.getD 0 0)

/-- `tighter` read through a stored table of levels. -/
theorem tighter_tab (q : ℕ) (T : List (List ℕ)) (hT : (levels q 44).map enc = T) (t w : ℕ) (h1 : 1 ≤ t)
    (h45 : t ≤ 45) : tighter q t w = tightD q (45 - t) t w ((T.drop (t - 1)).map fun (l : List ℕ) => l.getD 0 0) := by
  unfold tighter
  rw [← levels_drop q (45 - t) (t - 1), show 45 - t + (t - 1) = 44 by omega, ← hT, ← List.map_drop, List.map_map]
  exact congrArg _ (List.map_congr_left fun L _ => rfl)

#print axioms levels_tab
#print axioms sweepU_tab
#print axioms tighter_tab

end Uniform2754.IncompletePhaseLoss
