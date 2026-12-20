import Uniform2754IncompletePhase
/-!
The path bound of the Incomplete rows (judeallred-f1, CH40b).

A transcription of `path(q, t)` of `pack_join_phase.py`, the first entry of the rates of
`pack_join_incomp.py`, together with what it reads from `gap26_path.py`: the one-step return mean
`T` and the per-level send mean `send(r)`, both computed from the Uniform12 specs
(`decide.py` `specs('Uniform12')`).

Every value is a rational kept as a pair `(n, d)` for `n / d` without normalisation (`Qp`).

* `tuples`, `choices`: the source's `itertools.product` over digit ranges (lexicographic) and
  `guard_opt.choices`.
* `sendOf`, `send r`: `send(r)` over the block specs `seqU`; `tRet`: `T` over `gU`, `wU`.
* `pathL q Tg snd T k` lists `path(q, t)` for `t = 44 - k, …, 44`, with the counts `tighter` as
  the parameter `Tg`; `path q t` is the entry at `t` on the transcribed `tighter`.

The source keeps the step list next to the value and breaks ties of the value by it; only the
value is transcribed (a minimum does not depend on the tie break).

The stored block specs `seqU`, `gU`, `wU` are the source's `specs('Uniform12')` (the named input
`SpecsAreUniform12`); the weights of blocks 3 to 11 are the even spreads `uniformW`.  Only the
arithmetic is transcribed; the kernel checks of `IncompletePathData` compare it with values computed
by the source functions.  What the path value bounds in the process is the named input
`PathIsBound`; it is not proved here.
-/
namespace Uniform2754.IncompletePath

open IncompletePhaseLoss IncompletePhase

/-- A rational `n / d`, not normalised. -/
abbrev Qp := ℕ × ℕ

def qmul (a b : Qp) : Qp := (a.1 * b.1, a.2 * b.2)
def qle (a b : Qp) : Bool := decide (a.1 * b.2 ≤ b.1 * a.2)
/-- `min(a, b)` of the source: `a` unless `b` is strictly smaller. -/
def qmin (a b : Qp) : Qp := if qle a b then a else b

/-! ### The specs -/

/-- `itertools.product(*(range(c + 1) for c in caps))`, in its (lexicographic) order. -/
def tuples : List ℕ → List (List ℕ)
  | [] => [[]]
  | c :: cs => (List.range (c + 1)).flatMap fun x => (tuples cs).map (x :: ·)

/-- `guard_opt.choices(a, b, c, t)`. -/
def choices (a b c t : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (a + 1)).flatMap fun x =>
    (List.range' (t - x - c) (min b (t - x) + 1 - (t - x - c))).map fun y => (x, y, t - x - y)

/-- The even spread of `r` over `n` words: word `i` has weight `(i+1) r / n - i r / n`. -/
def uniformW (r n : ℕ) : List ℕ := (List.range n).map fun i => (i + 1) * r / n - i * r / n

/-- A block spec `(caps, s, w)`. -/
abbrev Blk := List ℕ × ℕ × List ℕ

def w0 : List ℕ :=
  [4, 3, 2, 1, 2, 2, 4, 4, 2, 2, 1, 2, 1, 2, 4, 2, 2, 1, 2, 2, 2, 3, 1, 2, 1, 2, 2, 1, 1, 1, 2, 2, 1, 1, 2, 2, 1, 2, 2, 3, 4, 4, 4, 2, 1, 2, 1, 2, 2, 4, 3, 0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 2, 1, 1, 0, 2, 1, 1, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 0, 2, 2, 1, 2, 1, 1, 2, 2, 2, 1, 2, 1, 0, 0, 1, 2, 0, 0, 1, 2, 0, 2, 2, 1, 2, 1, 1, 2, 1, 1, 1, 0, 1, 2, 2, 0, 2, 2, 1, 1, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 3, 3, 2, 2, 2, 4, 4, 4]

def w1 : List ℕ :=
  [1, 1, 1, 1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2, 2, 1, 2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 2, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 2, 2, 1, 2, 1, 2, 2, 2, 1, 1, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2]

/-- `specs('Uniform12')[0]`: the eleven blocks, four levels each. -/
def seqU : List Blk :=
  [([7, 7, 7, 7], 8, w0), ([6, 6, 6, 6], 9, w1)] ++
  List.replicate 6 ([8, 8, 8, 8], 12, uniformW 1445 375) ++
  List.replicate 3 ([7, 7, 7, 7], 12, uniformW 2025 315)

/-- `specs('Uniform12')[1]`. -/
def gU : ℕ × ℕ × ℕ × ℕ := (11, 13, 22, 22)
def wU : List ℕ :=
  [4, 3, 3, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 0, 0, 0, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 3, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 3, 3, 1, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 3, 3, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 3, 3]

/-- `send(r)` for one block and level `k = (r - 1) % 4`: the sum of `i · j` over the pairs of
weighted words whose digits `k` satisfy `a ≥ b`, over the squared total weight. -/
def sendOf (b : Blk) (k : ℕ) : Qp :=
  let p := (((tuples b.1).filter fun x => x.sum = b.2.1).map fun x => x.getD k 0).zip b.2.2
  (p.foldl (fun acc ai => p.foldl (fun s bj => if bj.1 ≤ ai.1 then s + ai.2 * bj.2 else s) acc) 0,
    b.2.2.sum ^ 2)

/-- `send(r)` for `1 ≤ r ≤ 44`, where the source defines it. -/
def send (r : ℕ) : Qp :=
  if 1 ≤ r ∧ r ≤ 44 then sendOf (seqU.getD ((r - 1) / 4) ([], 0, [])) ((r - 1) % 4) else (0, 1)

/-- The source's `words`: each choice repeated by its weight. -/
def wordsU : List (ℕ × ℕ × ℕ) :=
  ((choices gU.1 gU.2.1 gU.2.2.1 gU.2.2.2).zip wU).flatMap fun pn => List.replicate pn.2 pn.1

/-- `T`: the sum over ordered pairs of words `(a, b, z)`, `(_, _, c)` of `[c ≤ z] + [c = 0 ∧ b = g₁]`,
over the squared number of words. -/
def tRet : Qp :=
  (wordsU.foldl (fun acc x => wordsU.foldl (fun s y =>
      s + (if y.2.2 ≤ x.2.2 then 1 else 0) + (if y.2.2 = 0 ∧ x.2.1 = gU.2.1 then 1 else 0)) acc) 0,
    wordsU.length ^ 2)

/-! ### The path -/

/-- The direct term of `path(q, t)`: `T q ⌈2^h / 2049⌉ / 2^h` with `h = 46 - t`. -/
def base (T : Qp) (q t : ℕ) : Qp := (T.1 * q * ((2 ^ (46 - t) + 2048) / 2049), T.2 * 2 ^ (46 - t))

/-- The term of a first hop of `h` levels to `r = t + h`: `(q send(r) + tighter(q, r, 2^h)) / 2^h`
times `path(q, r)`. -/
def hop (q : ℕ) (Tg : ℕ → ℕ → ℕ) (snd : ℕ → Qp) (r h : ℕ) (prev : Qp) : Qp :=
  qmul (q * (snd r).1 + Tg r (2 ^ h) * (snd r).2, (snd r).2 * 2 ^ h) prev

/-- `path(q, t)` from the list `L` of `path(q, t + 1), path(q, t + 2), …`: the hops `h = 1, …,
min(11, 44 - t)` in order, skipping those that stay in the block of `t`. -/
def pathAt (q : ℕ) (Tg : ℕ → ℕ → ℕ) (snd : ℕ → Qp) (T : Qp) (t : ℕ) (L : List Qp) : Qp :=
  (List.range (min 11 (44 - t))).foldl (fun best j =>
      if (t + (j + 1) - 1) / 4 = (t - 1) / 4 then best
      else qmin best (hop q Tg snd (t + (j + 1)) (j + 1) (L.getD j (0, 1))))
    (base T q t)

/-- `path(q, 44 - k), …, path(q, 44)`. -/
def pathL (q : ℕ) (Tg : ℕ → ℕ → ℕ) (snd : ℕ → Qp) (T : Qp) : ℕ → List Qp
  | 0 => [pathAt q Tg snd T 44 []]
  | k + 1 => pathAt q Tg snd T (43 - k) (pathL q Tg snd T k) :: pathL q Tg snd T k

/-- `path(q, t)` of the source for `1 ≤ t ≤ 44`, on the transcribed counts. -/
def path (q t : ℕ) : Qp := (pathL q (tgt q) send tRet 43).getD (t - 1) (0, 1)

/-! ### From stored tables -/

/-- `send` from a stored list (`r = 1, …, 44`). -/
def sendT (SD : List Qp) : ℕ → Qp := fun r => if 1 ≤ r ∧ r ≤ 44 then SD.getD (r - 1) (0, 1) else (0, 1)

theorem send_eq (SD : List Qp) (h : ∀ r, 1 ≤ r → r ≤ 44 → send r = SD.getD (r - 1) (0, 1)) :
    send = sendT SD := by
  funext r
  unfold sendT
  split_ifs with g
  · exact h r g.1 g.2
  · unfold send; rw [if_neg g]

/-- From the checks of one load: the stored path values are the transcribed ones.  `T` is the
level table of `IncompletePhaseLossData`, `SD` the stored `send`, `PL` the stored `path(q, t)` for
`t = 1, …, 44`. -/
theorem path_tab (q : ℕ) (T : List (List ℕ)) (SD : List Qp) (tv : Qp) (PL : List Qp)
    (hT : (levels q 44).map enc = T) (hS : send = sendT SD) (hR : tRet = tv)
    (hP : pathL q (tgtT q T) (sendT SD) tv 43 = PL) (t : ℕ) : path q t = PL.getD (t - 1) (0, 1) := by
  unfold path
  rw [tgt_eq q T hT, hS, hR, hP]

#print axioms send_eq
#print axioms path_tab

end Uniform2754.IncompletePath
