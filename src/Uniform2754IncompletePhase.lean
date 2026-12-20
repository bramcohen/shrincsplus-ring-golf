import Uniform2754IncompletePhaseLoss
/-!
The phase bounds of the Incomplete rows (judeallred-f1, CH40b).

A transcription of the phase functions that the rows read: `holes` of `stage_probe.py` and of
`pack_join_phase.py`, and `point`, `step`, `reach`, `phase` of `pack_join_incomp.py` (the exact
rational versions; the script rounds `phase` upward to binary64 afterwards, which is not
transcribed).

Every value is a dyadic rational, kept as a pair `(n, e)` for `n / 2^e` without normalisation
(`Dy`).  The functions take the level counts as parameters `U` (for `sweep(q)[0]`) and `Tg` (for
`tighter(q, ·, ·)`), so that they can be evaluated on stored tables; `swU`, `tgt` are the counts of
`IncompletePhaseLoss`, guarded to the levels `1, …, 45` where the source defines them, and
`swU_eq`, `tgt_eq` identify them with their table forms.

* `oldHoles q r`, `holesOf q U Tg r`: the two `holes(q, r)`.
* `stepOf`, `reachRow`, `phaseOf`: `step(q, r, h)`, the list of `reach(q, t, r)` and
  `phase(b, q, t)` before its final rounding.

Only the arithmetic is transcribed; the kernel checks of `IncompletePhaseData` compare it with
values computed by the source functions.  What these numbers bound in the process is the named
input `PhaseIsBound`; it is not proved here.
-/
namespace Uniform2754.IncompletePhase

open IncompleteCap IncompletePhaseLoss

/-- A dyadic rational `n / 2^e`, not normalised. -/
abbrev Dy := ℕ × ℕ

def dmul (a b : Dy) : Dy := (a.1 * b.1, a.2 + b.2)
def dle (a b : Dy) : Bool := decide (a.1 * 2 ^ b.2 ≤ b.1 * 2 ^ a.2)
def dmin (a b : Dy) : Dy := if dle a b then a else b
def done : Dy := (1, 0)

/-- The least element of a list, the first among equals; `done` for the empty list. -/
def dminList : List Dy → Dy
  | [] => done
  | x :: xs => xs.foldl dmin x

/-- The sum over `i = 1, …, h` of `q · min(n, 2^i) · 2^(h - i)`. -/
def zsum (q n h : ℕ) : ℕ := ((List.range h).map fun j => q * min n (2 ^ (j + 1)) * 2 ^ (h - (j + 1))).sum

/-- One round of the inner loop of `holes` at span `h`: `tot` and `v` are the count and the window
count at level `r + h`. -/
def hRound (q tot v h n : ℕ) : ℕ :=
  min n (if v + 1 < 2 ^ h then
      min ((zsum q n h + min n (2 ^ h) * tot) / (2 ^ h - 1)) (zsum q n h / (2 ^ h - 1 - v))
    else (zsum q n h + min n (2 ^ h) * tot) / (2 ^ h - 1))

/-- The loop of `holes` over the spans `h, h + 1, …` (`k` of them), each run to its fixed point. -/
def holesFrom (q : ℕ) (tot : ℕ → ℕ) (cp : ℕ → ℕ → ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => n
  | k + 1, h, n => holesFrom q tot cp r k (h + 1) (settle (hRound q (tot (r + h)) (cp (r + h) (2 ^ h)) h) (n + 1) n)

/-- `stage_probe.holes(q, r)`. -/
def oldHoles (q r : ℕ) : ℕ := holesFrom q (total q) (cap q) r (min 11 (44 - r)) 1 2049

/-- `pack_join_phase.holes(q, r)`. -/
def holesOf (q : ℕ) (U : ℕ → ℕ) (Tg : ℕ → ℕ → ℕ) (r : ℕ) : ℕ :=
  holesFrom q U Tg r (min 11 (44 - r)) 1 (oldHoles q r)

/-- `point(h)`. -/
def point (h : ℕ) : Dy := ((2 ^ h + 2048) / 2049, h)

/-- `step(q, r, h)`, with `H` for `holes(q, ·)`. -/
def stepOf (q : ℕ) (U : ℕ → ℕ) (Tg : ℕ → ℕ → ℕ) (H : ℕ → ℕ) (r h : ℕ) : Dy :=
  dmin done (dmin
    (2 ^ h / 2049 * (q + U r) + (if 2 ^ h % 2049 = 0 then 0 else min (2 ^ h % 2049) (q + Tg r (2 ^ h % 2049))), h)
    (dmul (point h) (H r, 0)))

/-- The products `x_j · f (j + 1)` along a list. -/
def mulGo (f : ℕ → Dy) : ℕ → List Dy → List Dy
  | _, [] => []
  | j, x :: xs => dmul x (f (j + 1)) :: mulGo f (j + 1) xs

/-- `reach(q, t, t + n), …, reach(q, t, t)`, in that order, for a step function `stp r h`. -/
def reachRow (stp : ℕ → ℕ → Dy) (t : ℕ) : ℕ → List Dy
  | 0 => [done]
  | n + 1 => dminList (mulGo (stp (t + n + 1)) 0 (reachRow stp t n)) :: reachRow stp t n

/-- `phase(b, q, t)` before its final rounding, for `t < b`. -/
def phaseOf (stp : ℕ → ℕ → Dy) (b t : ℕ) : Dy :=
  dmin done (dmul (2049, 0) (dminList (mulGo point 0 (reachRow stp t (b - 1 - t)))))

/-! ### The counts, guarded to the levels where the source defines them -/

def swU (q : ℕ) : ℕ → ℕ := fun t => if 1 ≤ t ∧ t ≤ 45 then sweepU q t else 0
def tgt (q : ℕ) : ℕ → ℕ → ℕ := fun t w => if 1 ≤ t ∧ t ≤ 45 then tighter q t w else 0

def swUT (T : List (List ℕ)) : ℕ → ℕ := fun t => if 1 ≤ t ∧ t ≤ 45 then (T.getD (t - 1) []).getD 0 0 else 0
def tgtT (q : ℕ) (T : List (List ℕ)) : ℕ → ℕ → ℕ := fun t w =>
  if 1 ≤ t ∧ t ≤ 45 then tightD q (45 - t) t w ((T.drop (t - 1)).map fun (l : List ℕ) => l.getD 0 0) else 0

theorem swU_eq (q : ℕ) (T : List (List ℕ)) (hT : (levels q 44).map enc = T) : swU q = swUT T := by
  funext t
  unfold swU swUT
  split_ifs with h
  · exact sweepU_tab q T hT t h.1 h.2
  · rfl

theorem tgt_eq (q : ℕ) (T : List (List ℕ)) (hT : (levels q 44).map enc = T) : tgt q = tgtT q T := by
  funext t w
  unfold tgt tgtT
  split_ifs with h
  · exact tighter_tab q T hT t w h.1 h.2
  · rfl

/-- `holes(q, ·)` on the levels `1, …, 44`, and from a stored list. -/
def holesG (q : ℕ) (U : ℕ → ℕ) (Tg : ℕ → ℕ → ℕ) : ℕ → ℕ := fun r =>
  if 1 ≤ r ∧ r ≤ 44 then holesOf q U Tg r else 0
def holesT (HL : List ℕ) : ℕ → ℕ := fun r => if 1 ≤ r ∧ r ≤ 44 then HL.getD (r - 1) 0 else 0

/-- The stored `holes` against the definition. -/
def holesOk (q : ℕ) (T : List (List ℕ)) (HL : List ℕ) : Bool :=
  decide ((List.range 44).map (fun i => holesOf q (swUT T) (tgtT q T) (i + 1)) = HL)

theorem holes_eq (q : ℕ) (T : List (List ℕ)) (HL : List ℕ) (h : holesOk q T HL = true) :
    holesG q (swUT T) (tgtT q T) = holesT HL := by
  have h1 := of_decide_eq_true h
  funext r
  unfold holesG holesT
  split_ifs with g
  · rw [← h1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp [show r - 1 + 1 = r by omega]
  · rfl

/-- `step(q, r, h)` on `2 ≤ r ≤ 43`, `1 ≤ h < r`, and from a stored table (row `r - 2`, entry
`h - 1`). -/
def stepG (q : ℕ) (U : ℕ → ℕ) (Tg : ℕ → ℕ → ℕ) (H : ℕ → ℕ) : ℕ → ℕ → Dy := fun r h =>
  if 2 ≤ r ∧ r ≤ 43 ∧ 1 ≤ h ∧ h < r then stepOf q U Tg H r h else (0, 0)
def stepT (S : List (List Dy)) : ℕ → ℕ → Dy := fun r h =>
  if 2 ≤ r ∧ r ≤ 43 ∧ 1 ≤ h ∧ h < r then (S.getD (r - 2) []).getD (h - 1) (0, 0) else (0, 0)

/-- Rows `lo + 2, …, lo + n + 1` of the stored `step` table against the definition. -/
def stepOk (q : ℕ) (T : List (List ℕ)) (HL : List ℕ) (S : List (List Dy)) (lo n : ℕ) : Bool :=
  (List.range n).all fun i => decide ((List.range (lo + i + 1)).map
    (fun j => stepOf q (swUT T) (tgtT q T) (holesT HL) (lo + i + 2) (j + 1)) = S.getD (lo + i) [])

theorem step_eq (q : ℕ) (T : List (List ℕ)) (HL : List ℕ) (S : List (List Dy))
    (h : ∀ r, 2 ≤ r → r ≤ 43 → (List.range (r - 1)).map
      (fun j => stepOf q (swUT T) (tgtT q T) (holesT HL) r (j + 1)) = S.getD (r - 2) []) :
    stepG q (swUT T) (tgtT q T) (holesT HL) = stepT S := by
  funext r hh
  unfold stepG stepT
  split_ifs with g
  · rw [← h r g.1 g.2.1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp [show hh - 1 + 1 = hh by omega]
  · rfl

theorem stepOk_spec (q : ℕ) (T : List (List ℕ)) (HL : List ℕ) (S : List (List Dy)) (lo n : ℕ)
    (h : stepOk q T HL S lo n = true) (r : ℕ) (h1 : lo + 2 ≤ r) (h2 : r < lo + n + 2) :
    (List.range (r - 1)).map (fun j => stepOf q (swUT T) (tgtT q T) (holesT HL) r (j + 1)) = S.getD (r - 2) [] := by
  unfold stepOk at h
  rw [List.all_eq_true] at h
  have := of_decide_eq_true (h (r - lo - 2) (List.mem_range.mpr (by omega)))
  rwa [show lo + (r - lo - 2) + 1 = r - 1 by omega, show lo + (r - lo - 2) + 2 = r by omega,
    show lo + (r - lo - 2) = r - 2 by omega] at this

/-- `step(q, ·, ·)` and `phase(b, q, t)` (before rounding) of the source, on the transcribed counts. -/
def stp (q : ℕ) : ℕ → ℕ → Dy := stepG q (swU q) (tgt q) (holesG q (swU q) (tgt q))
def phase (q b t : ℕ) : Dy := phaseOf (stp q) b t

/-- Stored values `(b, t, phase)` against the definition over a stored `step` table. -/
def phOk (S : List (List Dy)) (P : List (ℕ × ℕ × Dy)) : Bool :=
  P.all fun x => decide (phaseOf (stepT S) x.1 x.2.1 = x.2.2)

/-- From the table checks of one load: every stored phase value is the transcribed one. -/
theorem phase_tab (q : ℕ) (T : List (List ℕ)) (HL : List ℕ) (S : List (List Dy)) (P : List (ℕ × ℕ × Dy))
    (hT : (levels q 44).map enc = T) (hH : holesOk q T HL = true)
    (h0 : stepOk q T HL S 0 14 = true) (h1 : stepOk q T HL S 14 14 = true)
    (h2 : stepOk q T HL S 28 14 = true) (hP : phOk S P = true) :
    ∀ x ∈ P, phase q x.1 x.2.1 = x.2.2 := by
  have hs : stp q = stepT S := by
    unfold stp
    rw [swU_eq q T hT, tgt_eq q T hT, holes_eq q T HL hH]
    refine step_eq q T HL S fun r r2 r43 => ?_
    rcases Nat.lt_or_ge r 16 with g | g
    · exact stepOk_spec q T HL S 0 14 h0 r (by omega) (by omega)
    rcases Nat.lt_or_ge r 30 with g' | g'
    · exact stepOk_spec q T HL S 14 14 h1 r (by omega) (by omega)
    · exact stepOk_spec q T HL S 28 14 h2 r (by omega) (by omega)
  intro x hx
  unfold phOk at hP
  rw [List.all_eq_true] at hP
  unfold phase
  rw [hs]
  exact of_decide_eq_true (hP x hx)

/-- The stored `holes` are the transcribed ones. -/
theorem holes_tab (q : ℕ) (T : List (List ℕ)) (HL : List ℕ)
    (hT : (levels q 44).map enc = T) (hH : holesOk q T HL = true) :
    holesG q (swU q) (tgt q) = holesT HL := by
  rw [swU_eq q T hT, tgt_eq q T hT, holes_eq q T HL hH]

#print axioms phase_tab
#print axioms holes_tab
#print axioms swU_eq
#print axioms tgt_eq
#print axioms holes_eq
#print axioms step_eq
#print axioms stepOk_spec

end Uniform2754.IncompletePhase
