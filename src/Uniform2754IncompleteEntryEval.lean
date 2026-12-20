import Uniform2754IncompleteTopEval
/-!
The tables of the collapsed last block of the Incomplete suffix: checks and what they mean
(judeallred-f1, CH40b).

The last block is evaluated on the stored cut-32 vector one slice at a time, a slice being the
states with `x` names in the latest word (`IncompleteCollapseTop`).  Each slice is a seed step with
its own seed table, packed return rows and stored row.  This file holds the functions that the
kernel evaluates for them and their meaning; nothing here is data.

* `topNum TP k a u`: the numerator over `2^FT` of the stored cut-32 vector at `(k, a, u)`, the sum
  over the three penalty groups of digit `u` of the stored row.
* `vxChk`: a slice table `Vs` against the stored vector: `Vs[i][h] / 2^FV` is at least
  `h! · 2^(-11 h)` times `1/256` of the vector at `(i, x, h)` (`vxChk_spec`; `1/256` is the common
  scale of the slices, which keeps the digits of their packed return rows below `2^BP`).
* `paChk`: the slice table is digit-bounded and its packed return rows, at return fee `4 / 2^11`,
  are the stored ones (`paChk_spec`).
* `eChk`: the entry table `E` dominates the stored rows of all slices summed at each pair of entry
  degrees `(I, J)`; the slice `x` contributes its digit `J - x` (`eChk_spec`).
* `sum_shift_le`: the change of index from `(x, U)` to `J = U + x`.
-/
namespace Uniform2754.IncompleteEntryEval

open Finset IncompleteCells IncompletePoly2 IncompleteWordEval IncompleteMaskEval IncompleteMaskData
  IncompleteTopEval IncompleteSlotEval

/-- The three penalty groups of a stored row list at one digit. -/
def rowNum (R : List (List ℕ)) (a u : ℕ) : ℕ :=
  dg WY (List.getD (List.getD R 0 []) a 0) u + dg WY (List.getD (List.getD R 1 []) a 0) u
    + dg WY (List.getD (List.getD R 2 []) a 0) u

/-- The numerator over `2^FT` of the stored cut-32 vector at `(k, a, u)`. -/
def topNum (TP : List (List (List ℕ))) (k a u : ℕ) : ℕ :=
  dg WY (List.getD (List.getD (List.getD TP 0 []) k []) a 0) u
    + dg WY (List.getD (List.getD (List.getD TP 1 []) k []) a 0) u
    + dg WY (List.getD (List.getD (List.getD TP 2 []) k []) a 0) u

/-- A slice table against the stored vector. -/
def vxChk (TP : List (List (List ℕ))) (x : ℕ) (Vs : List (List ℕ)) : Bool :=
  (List.range 30).all fun i => (List.range 30).all fun h =>
    decide (i + x + h ≤ 29 →
      topNum TP i x h * h.factorial * 2 ^ FV ≤ look Vs i h * 2 ^ (11 * h) * 2 ^ (FT + 8))

theorem vxChk_spec (TP : List (List (List ℕ))) (x : ℕ) (Vs : List (List ℕ)) (hc : vxChk TP x Vs = true)
    (i h : ℕ) (hih : i + x + h ≤ 29) :
    (topNum TP i x h : ℚ≥0) / 2 ^ FT / 256 * (h.factorial : ℚ≥0) ≤ (look Vs i h : ℚ≥0) * 2 ^ (11 * h) / 2 ^ FV := by
  unfold vxChk at hc
  rw [List.all_eq_true] at hc
  have h1 := hc i (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := of_decide_eq_true (h1 h (List.mem_range.mpr (by omega))) hih
  rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have e : (2 : ℚ≥0) ^ FT * 256 = ((2 ^ (FT + 8) : ℕ) : ℚ≥0) := by
    rw [pow_add]; push_cast; norm_num
  rw [e]
  exact_mod_cast h2

/-- The slice table is digit-bounded and its packed return rows are the stored ones. -/
def paChk (Vs : List (List ℕ)) (PAx : List (List (List ℕ))) : Bool :=
  vsOk Vs && decide (pnaDef 4 0 5 Vs = List.getD PAx 0 []) && paOk (List.getD PAx 0 [])
    && decide (pnaDef 4 6 12 Vs = List.getD PAx 1 []) && paOk (List.getD PAx 1 [])
    && decide (pnaDef 4 13 29 Vs = List.getD PAx 2 []) && paOk (List.getD PAx 2 [])

theorem paChk_spec (Vs : List (List ℕ)) (PAx : List (List (List ℕ))) (h : paChk Vs PAx = true) :
    vsOk Vs = true
      ∧ (pnaDef 4 0 5 Vs = List.getD PAx 0 [] ∧ paOk (List.getD PAx 0 []) = true)
      ∧ (pnaDef 4 6 12 Vs = List.getD PAx 1 [] ∧ paOk (List.getD PAx 1 []) = true)
      ∧ (pnaDef 4 13 29 Vs = List.getD PAx 2 [] ∧ paOk (List.getD PAx 2 []) = true) := by
  unfold paChk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h0, ⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩

/-- The stored rows of all slices at the entry degrees `(I, J)`. -/
def eNum (TP5 : List (List (List ℕ))) (I J : ℕ) : ℕ :=
  ((List.range 30).map fun x => if x ≤ J ∧ I + J ≤ 29 then rowNum (List.getD TP5 x []) I (J - x) else 0).sum

/-- The entry table against the stored rows of the slices. -/
def eChk (TP5 : List (List (List ℕ))) (E : List (List ℕ)) : Bool :=
  (List.range 30).all fun I => (List.range 30).all fun J => decide (eNum TP5 I J ≤ look E I J)

theorem eChk_spec (TP5 : List (List (List ℕ))) (E : List (List ℕ)) (h : eChk TP5 E = true) (I J : ℕ)
    (hI : I < 30) (hJ : J < 30) :
    ∑ x ∈ range 30, (if x ≤ J ∧ I + J ≤ 29 then rowNum (List.getD TP5 x []) I (J - x) else 0) ≤ look E I J := by
  unfold eChk at h
  rw [List.all_eq_true] at h
  have h1 := h I (List.mem_range.mpr hI)
  rw [List.all_eq_true] at h1
  have h2 := of_decide_eq_true (h1 J (List.mem_range.mpr hJ))
  unfold eNum at h2
  rwa [sum_map_range] at h2

/-- At most one `U` in a finite set has `U + x = J`. -/
theorem sum_ite_shift (s : Finset ℕ) (x J : ℕ) (c : ℚ≥0) : ∑ U ∈ s, (if J = U + x then c else 0) ≤ c := by
  by_cases hx : x ≤ J
  · have e : ∀ U, (J = U + x) ↔ (J - x = U) := fun U => by omega
    simp only [e, sum_ite_eq]
    split_ifs
    · exact le_rfl
    · exact zero_le
  · rw [sum_eq_zero fun U _ => by rw [if_neg (by omega)]]
    exact zero_le

/-- **The change of index** from the slice `x` and its digit `U` to the entry degree `J = U + x`. -/
theorem sum_shift_le (I : ℕ) (w : ℕ → ℚ≥0) (d : ℕ → ℕ → ℚ≥0) :
    ∑ x ∈ range 30, ∑ U ∈ range 30, (if I + U + x ≤ 29 then w (U + x) * d x U else 0)
      ≤ ∑ J ∈ range 30, w J * ∑ x ∈ range 30, (if x ≤ J ∧ I + J ≤ 29 then d x (J - x) else 0) := by
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  calc ∑ U ∈ range 30, (if I + U + x ≤ 29 then w (U + x) * d x U else 0)
      ≤ ∑ U ∈ range 30, ∑ J ∈ range 30,
          (if J = U + x then w J * (if x ≤ J ∧ I + J ≤ 29 then d x (J - x) else 0) else 0) := by
        refine sum_le_sum fun U _ => ?_
        split_ifs with hc
        · rw [sum_ite_eq' (range 30) (U + x) fun J => w J * (if x ≤ J ∧ I + J ≤ 29 then d x (J - x) else 0),
            if_pos (mem_range.mpr (by omega)), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel]
        · exact zero_le
    _ = ∑ J ∈ range 30, ∑ U ∈ range 30,
          (if J = U + x then w J * (if x ≤ J ∧ I + J ≤ 29 then d x (J - x) else 0) else 0) := sum_comm
    _ ≤ ∑ J ∈ range 30, w J * (if x ≤ J ∧ I + J ≤ 29 then d x (J - x) else 0) :=
        sum_le_sum fun J _ => sum_ite_shift _ x J _

#print axioms vxChk_spec
#print axioms paChk_spec
#print axioms eChk_spec
#print axioms sum_shift_le

/-! ### Generators (used only through `eval%`) and check macros -/

def vxGen (TP : List (List (List ℕ))) (x : ℕ) : List (List ℕ) :=
  (List.range 30).map fun i => (List.range (30 - i)).map fun h =>
    if i + x + h ≤ 29 then cdiv (topNum TP i x h * h.factorial * 2 ^ FV) (2 ^ (11 * h) * 2 ^ (FT + 8)) else 0

/-- The slice tables, their packed return rows, their stored rows and the entry table. -/
def entryGen (TP : List (List (List ℕ))) (M0f M0t M1f M1t M2f M2t : List (List P2))
    (Ws : List (List (List (List ℕ)))) :
    List (List (List ℕ)) × List (List (List (List ℕ))) × List (List (List ℕ)) × List (List ℕ) :=
  let Vx := (List.range 30).map (vxGen TP)
  let PA5 := Vx.map fun Vs => [pnaDef 4 0 5 Vs, pnaDef 4 6 12 Vs, pnaDef 4 13 29 Vs]
  let Wf := List.getD Ws 0 []
  let Wt := List.getD Ws 1 []
  let TP5 := PA5.map fun PAx =>
    [topGenRow 0 (topRows 0 M0f M0t Wf Wt (List.getD PAx 0 []) (wsDef 5)),
     topGenRow 0 (topRows 0 M1f M1t Wf Wt (List.getD PAx 1 []) (wsDef 12)),
     topGenRow 0 (topRows 0 M2f M2t Wf Wt (List.getD PAx 2 []) (wsDef 29))]
  (Vx, PA5, TP5, (List.range 30).map fun I => (List.range 30).map fun J => eNum TP5 I J)

open Lean Elab Command in
/-- `entry_pre pfx TP Vx PA5` states the thirty checks `pfx_x` of the slice tables `Vx` against the
stored vector `TP` and of the packed return rows `PA5`, each by `decide +kernel`, and collects them
as `pfx_all`. -/
elab "entry_pre " pfx:ident TP:term:max Vx:term:max PA5:term:max : command => do
  for x in [0:30] do
    let name := mkIdent (pfx.getId.appendAfter s!"_{x}")
    elabCommand (← `(set_option maxRecDepth 100000 in
      theorem $name : (vxChk $TP $(quote x) (List.getD $Vx $(quote x) [])
          && paChk (List.getD $Vx $(quote x) []) (List.getD $PA5 $(quote x) [])) = true := by decide +kernel))
  let tacs ← (List.range 30).toArray.mapM fun x => do
    let name := mkIdent (pfx.getId.appendAfter s!"_{x}")
    `(tactic| exact $name)
  elabCommand (← `(theorem $(mkIdent (pfx.getId.appendAfter "_all")) :
      ∀ x < 30, (vxChk $TP x (List.getD $Vx x []) && paChk (List.getD $Vx x []) (List.getD $PA5 x [])) = true := by
    intro x hx
    interval_cases x
    $[· $tacs:tactic]*))

open Lean Elab Command in
/-- `entry_rows pfx g MTf MTt Ws PA5 ws TP5` states the thirty checks `pfx_x` of the stored rows of
the penalty group `g`, one per slice, each by `decide +kernel` on `topChk` at zero centers, and
collects them as `pfx_all`. -/
elab "entry_rows " pfx:ident g:num MTf:term:max MTt:term:max Ws:term:max PA5:term:max ws:term:max
    TP5:term:max : command => do
  for x in [0:30] do
    let name := mkIdent (pfx.getId.appendAfter s!"_{x}")
    elabCommand (← `(set_option maxRecDepth 100000 in
      theorem $name : topChk 0 $MTf $MTt (List.getD $Ws 0 []) (List.getD $Ws 1 [])
          (List.getD (List.getD $PA5 $(quote x) []) $g []) $ws
          (List.getD (List.getD $TP5 $(quote x) []) $g []) = true := by decide +kernel))
  let tacs ← (List.range 30).toArray.mapM fun x => do
    let name := mkIdent (pfx.getId.appendAfter s!"_{x}")
    `(tactic| exact $name)
  elabCommand (← `(theorem $(mkIdent (pfx.getId.appendAfter "_all")) :
      ∀ x < 30, topChk 0 $MTf $MTt (List.getD $Ws 0 []) (List.getD $Ws 1 [])
        (List.getD (List.getD $PA5 x []) $g []) $ws (List.getD (List.getD $TP5 x []) $g []) = true := by
    intro x hx
    interval_cases x
    $[· $tacs:tactic]*))

end Uniform2754.IncompleteEntryEval
