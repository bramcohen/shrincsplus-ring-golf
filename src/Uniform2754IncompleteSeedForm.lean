import Uniform2754IncompleteTopEval
import Uniform2754IncompleteSpec
/-!
The seed of the Incomplete suffix fold as a closed form (judeallred-f1, CH40b).

`virt k h` is the terminal value of `k` specified centers and `h` further ordered names at cut 36:
the exact rational that `alias29_exact8.py` evaluates at `N = 29` and `alias29_virtual.py` writes to
`alias29_virtual.csv` (465 rows).  This file transcribes that evaluation as a definition, stage by
stage, and proves how each stage is read off a packed number.  Nothing here is data except the
fifteen fees `invoice`, which restate `Alias29PinAllInvoice.invoice` (that module's import closure
reaches generated tables that this repository leaves out, so it is not imported).

The stages, in the order of the script:

* `law`: the words of the cut-32 law `spec32` (four digits at most 7 with sum 12) with their
  weights; `cdfC` counts the weight of the words strictly below a threshold in every digit.
* `atoms`: for a word and a mask, the threshold keeps the digits of the mask and sets the others to
  8; `atomOf` is the script's `atom`, four numbers `(a, b, x, y)`.  A centered label multiplies the
  survivor polynomial by `a + b X`, a fresh one by `x + y X`.
* `Pp k h z`: the survivor polynomial of `k` centers and `h` fresh labels over the masks of `z`
  digits (`P[k,h,z]`), as a polynomial with natural coefficients.
* `Qf`: `P` against the fees (`Q[k,h,z,m]`).
* `AYp k h m`: the script's `accum[m]`, a polynomial in the window index: the product of the
  `z`-polynomial of `P` and the `a`-polynomial of `Q`, summed over the split `j` of the fresh labels
  and the survivors `i`.
* `resZ`: `accum` against the powers of the series `rho` (`polyRow`, signed), with the counting
  factors; `virtNum` is its value (`toNat`; the script asserts it is not negative) and `virtDen` the
  denominator `R^2 D^(2(k+h)) 1020^5 h!`.

The stage functions `cfS`, `qfS`, `acS` carry a guard (`k + h ≤ 29`, window and fee indices below
5) outside which they are zero.  The formula never reads outside the guard; the guard only makes each
stage equal, as a function, to a table lookup.

Evaluation.  A polynomial with natural coefficients whose value at 1 is below `2^w` has its
coefficients as the base-`2^w` digits of its value at `2^w` (`coeff_of_eval`).  So each stage is one
packed number per index (`pEval`, `ayEval`), checked against a stored table together with its value
at 1 (`pChk`, `aChk`; the two window polynomials inside `accum` are first tabulated at `2^WY` and at
1, `pyChk`, `qyChk`); `qChk` checks the fee stage and `hvChk` the final comparison with a seed
table.  `hv_of` puts the checks together: the bound `hv` that the suffix theorems assume.
-/
namespace Uniform2754.IncompleteSeedForm

open Finset Polynomial IncompleteLaw IncompleteCells IncompleteWordEval IncompleteTopEval

/-- `D = 16 R` with `R = 2025`, the weight of the law. -/
def Dd : ℕ := 16 * 2025

/-- An atom `(a, b, x, y, v)`: the two linear factors and the weight. -/
abbrev Atom := ℕ × ℕ × ℕ × ℕ × ℕ

/-! ### The law and its thresholds -/

/-- The words of the cut-32 law with their weights. -/
def law : List (Word × ℕ) :=
  (List.range spec32.count).map fun j => (spec32.word j, uniformWt spec32.r spec32.count j)

/-- Thresholds have digits at most 8 (every digit of a word is below 8). -/
def clamp (s : Word) : Word := (min s.1 8, min s.2.1 8, min s.2.2.1 8, min s.2.2.2 8)

def below (a s : Word) : Bool :=
  decide (a.1 < s.1) && decide (a.2.1 < s.2.1) && decide (a.2.2.1 < s.2.2.1) && decide (a.2.2.2 < s.2.2.2)

/-- The weight of the words strictly below `s` in every digit. -/
def cdfOf (ws : List (Word × ℕ)) (s : Word) : ℕ := (ws.map fun p => if below p.1 s then p.2 else 0).sum

def cdfC (ws : List (Word × ℕ)) (s : Word) : ℕ := cdfOf ws (clamp s)

def enc (s : Word) : ℕ := ((s.1 * 9 + s.2.1) * 9 + s.2.2.1) * 9 + s.2.2.2
def dec (n : ℕ) : Word := (n / 729, n / 81 % 9, n / 9 % 9, n % 9)

/-- One of 81 parts of the table of `cdfOf` over all thresholds. -/
def cdfChunk (ws : List (Word × ℕ)) (c : ℕ) : List ℕ := (List.range 81).map fun r => cdfOf ws (dec (c * 81 + r))

/-- `cdfC` read from a stored table. -/
def ctAt (CT : List (List ℕ)) (s : Word) : ℕ := look CT (enc (clamp s) / 81) (enc (clamp s) % 81)

theorem cdf_tab (ws : List (Word × ℕ)) (CT : List (List ℕ)) (h : ∀ c < 81, cdfChunk ws c = List.getD CT c [])
    (s : Word) : cdfC ws s = ctAt CT s := by
  unfold cdfC ctAt look
  set t := clamp s with ht
  have h1 : t.1 ≤ 8 := by rw [ht]; exact min_le_right _ _
  have h2 : t.2.1 ≤ 8 := by rw [ht]; exact min_le_right _ _
  have h3 : t.2.2.1 ≤ 8 := by rw [ht]; exact min_le_right _ _
  have h4 : t.2.2.2 ≤ 8 := by rw [ht]; exact min_le_right _ _
  have he : enc t < 6561 := by unfold enc; omega
  have hd : dec (enc t) = t := by
    unfold dec enc
    refine Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
      (by dsimp only; omega)))
  rw [← h (enc t / 81) (by omega)]
  unfold cdfChunk
  rw [getD_map_range, if_pos (Nat.mod_lt _ (by norm_num)), Nat.div_add_mod' (enc t) 81, hd]

/-! ### Atoms -/

/-- The threshold of a word under a mask: digits outside the mask are set to 8. -/
def thr (t : Word) (m : ℕ) : Word :=
  (if m % 2 = 1 then t.1 else 8, if m / 2 % 2 = 1 then t.2.1 else 8, if m / 4 % 2 = 1 then t.2.2.1 else 8,
    if m / 8 % 2 = 1 then t.2.2.2 else 8)

def dig (u : Word) : ℕ → ℕ
  | 0 => u.1
  | 1 => u.2.1
  | 2 => u.2.2.1
  | _ => u.2.2.2

/-- The threshold restricted to the digits `i ≤ · < j`. -/
def win (u : Word) (i j : ℕ) : Word :=
  (if i ≤ 0 ∧ 0 < j then u.1 else 8, if i ≤ 1 ∧ 1 < j then u.2.1 else 8, if i ≤ 2 ∧ 2 < j then u.2.2.1 else 8,
    if i ≤ 3 ∧ 3 < j then u.2.2.2 else 8)

def live1 (c : Word → ℕ) (u : Word) (i : ℕ) : ℕ :=
  ((List.range 4).map fun j => if i ≤ j ∧ dig u j = 8 then c (win u i j) * 2 ^ (3 - j + i) else 0).sum

def live2 (c : Word → ℕ) (u : Word) (i : ℕ) : ℕ := c (win u i 4) * 2 ^ i

/-- The script's `atom`. -/
def atomOf (c : Word → ℕ) (u : Word) : ℕ × ℕ × ℕ × ℕ :=
  (live1 c u 0, live2 c u 0,
    ((List.range 4).map fun i => (if dig u i = 8 then Dd else 0) + 16 * c (win u i (i + 1)) + live1 c u (i + 1)).sum / 2,
    ((List.range 4).map fun i => live2 c u (i + 1)).sum / 2)

/-- The atoms of one mask, one per word. -/
def atoms (c : Word → ℕ) (ws : List (Word × ℕ)) (m : ℕ) : List Atom :=
  ws.map fun p => ((atomOf c (thr p.1 m)).1, (atomOf c (thr p.1 m)).2.1, (atomOf c (thr p.1 m)).2.2.1,
    (atomOf c (thr p.1 m)).2.2.2, p.2)

def popc (m : ℕ) : ℕ := m % 2 + m / 2 % 2 + m / 4 % 2 + m / 8 % 2

/-- The atoms of the masks with `z` digits. -/
def atomsZ (A : ℕ → List Atom) (z : ℕ) : List Atom :=
  (List.range 16).flatMap fun m => if popc m = z then A m else []

/-- The atoms by mask. -/
def atS : ℕ → List Atom := fun m => if m < 16 then atoms (cdfC law) law m else []

def atT (AT : List (List Atom)) : ℕ → List Atom := fun m => if m < 16 then List.getD AT m [] else []

/-! ### Polynomials and their packed values -/

theorem eval_lsum {α : Type} (L : List α) (f : α → ℕ[X]) (B : ℕ) :
    ((L.map f).sum).eval B = (L.map fun t => (f t).eval B).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

/-- **Coefficients as digits.**  A polynomial with natural coefficients whose value at 1 is below
`2^w` has its coefficients as the base-`2^w` digits of its value at `2^w`. -/
theorem coeff_of_eval (p : ℕ[X]) (w : ℕ) (h : p.eval 1 < 2 ^ w) (i : ℕ) : p.coeff i = dg w (p.eval (2 ^ w)) i := by
  have hc : ∀ l, p.coeff l < 2 ^ w := by
    intro l
    refine lt_of_le_of_lt ?_ h
    rw [eval_eq_sum_range]
    by_cases hl : l ≤ p.natDegree
    · refine le_trans (le_of_eq ?_) (single_le_sum (f := fun i => p.coeff i * 1 ^ i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.lt_succ_of_le hl)))
      simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact Nat.zero_le _
  rw [eval_eq_sum_range]
  exact (dg_val w p.coeff (p.natDegree + 1) hc
    (fun l hl => coeff_eq_zero_of_natDegree_lt (by omega)) i).symm

/-- The survivor polynomial of `k` centers and `h` fresh labels over the masks of `z` digits. -/
noncomputable def Pp (A : ℕ → List Atom) (k h z : ℕ) : ℕ[X] :=
  ((atomsZ A z).map fun t => C t.2.2.2.2 * (C t.1 + C t.2.1 * X) ^ k * (C t.2.2.1 + C t.2.2.2.1 * X) ^ h).sum

/-- Its value at `B`. -/
def pEval (A : ℕ → List Atom) (k h z B : ℕ) : ℕ :=
  ((atomsZ A z).map fun t => t.2.2.2.2 * (t.1 + t.2.1 * B) ^ k * (t.2.2.1 + t.2.2.2.1 * B) ^ h).sum

theorem eval_Pp (A : ℕ → List Atom) (k h z B : ℕ) : (Pp A k h z).eval B = pEval A k h z B := by
  unfold Pp pEval
  rw [eval_lsum]
  simp only [eval_mul, eval_C, eval_add, eval_pow, eval_X]

/-- The fifteen fees (`Alias29PinAllInvoice.invoice`). -/
def invoice : ℕ → ℕ → ℕ
  | 0, 2 => 37114784
  | 0, 3 => 4209666811824
  | 0, 4 => 74020914810300032
  | 1, 0 => 2320
  | 1, 1 => 141335108
  | 1, 2 => 2333184107268
  | 1, 3 => 25941706890394892
  | 2, 0 => 78740632
  | 2, 1 => 811814456340
  | 2, 2 => 7106407847173684
  | 3, 0 => 215389451032
  | 3, 1 => 1646009310146444
  | 4, 0 => 341024534783368
  | _, _ => 0

def fee (d m : ℕ) : ℕ := invoice d m * 1020 ^ (4 - d - m)

/-- The binomial coefficient, by factorials. -/
def binom (n k : ℕ) : ℕ := n.factorial / (k.factorial * (n - k).factorial)

/-- The fee of `i` survivors at fee index `m`. -/
def G (i m : ℕ) : ℕ := ((List.range (min i (4 - m) + 1)).map fun d => binom i d * fee d m).sum

/-- `P` against the fees. -/
def Qf (cf : ℕ → ℕ → ℕ → ℕ → ℕ) (k h z m : ℕ) : ℕ := ((List.range (k + h + 1)).map fun i => cf k h z i * G i m).sum

/-- The coefficients of `P`, guarded. -/
noncomputable def cfS : ℕ → ℕ → ℕ → ℕ → ℕ := fun k h z i => if k + h ≤ 29 ∧ z < 5 then (Pp atS k h z).coeff i else 0

def cfT (PT : List (List (List ℕ))) : ℕ → ℕ → ℕ → ℕ → ℕ := fun k h z i =>
  if k + h ≤ 29 ∧ z < 5 then dg 600 (List.getD (List.getD (List.getD PT k []) h []) z 0) i else 0

noncomputable def qfS : ℕ → ℕ → ℕ → ℕ → ℕ := fun k h z m => if k + h ≤ 29 ∧ z < 5 ∧ m < 5 then Qf cfS k h z m else 0

def qfT (QT : List (List (List (List ℕ)))) : ℕ → ℕ → ℕ → ℕ → ℕ := fun k h z m =>
  if k + h ≤ 29 ∧ z < 5 ∧ m < 5 then List.getD (List.getD (List.getD (List.getD QT k []) h []) z []) m 0 else 0

/-- The polynomial of a function of five window indices. -/
noncomputable def five (f : ℕ → ℕ) : ℕ[X] := C (f 0) + C (f 1) * X + C (f 2) * X ^ 2 + C (f 3) * X ^ 3 + C (f 4) * X ^ 4

def fiveE (f : ℕ → ℕ) (B : ℕ) : ℕ := f 0 + f 1 * B + f 2 * B ^ 2 + f 3 * B ^ 3 + f 4 * B ^ 4

/-- The script's `accum[m]` at `(k, h)`, a polynomial in the window index. -/
noncomputable def AYp (cf qf : ℕ → ℕ → ℕ → ℕ → ℕ) (k h m : ℕ) : ℕ[X] :=
  ((List.range (h + 1)).map fun j => ((List.range (k + j + 1)).map fun i =>
    C (binom h j * Dd ^ (k + h - i)) * five (fun z => cf k j z i) * five (fun a => qf i (h - j) a m)).sum).sum

def ayEval (cf qf : ℕ → ℕ → ℕ → ℕ → ℕ) (k h m B : ℕ) : ℕ :=
  ((List.range (h + 1)).map fun j => ((List.range (k + j + 1)).map fun i =>
    binom h j * Dd ^ (k + h - i) * fiveE (fun z => cf k j z i) B * fiveE (fun a => qf i (h - j) a m) B).sum).sum

theorem eval_AYp (cf qf : ℕ → ℕ → ℕ → ℕ → ℕ) (k h m B : ℕ) : (AYp cf qf k h m).eval B = ayEval cf qf k h m B := by
  unfold AYp ayEval five fiveE
  simp only [eval_lsum, eval_mul, eval_C, eval_add, eval_pow, eval_X]

/-- The same sum with the two window polynomials already evaluated. -/
def ayE (pY qY : ℕ → ℕ → ℕ → ℕ) (k h m : ℕ) : ℕ :=
  ((List.range (h + 1)).map fun j => ((List.range (k + j + 1)).map fun i =>
    binom h j * Dd ^ (k + h - i) * pY k j i * qY i (h - j) m).sum).sum

/-- The window polynomial of `P` at `B`, guarded. -/
def pyG (cf : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ) : ℕ → ℕ → ℕ → ℕ := fun k j i =>
  if k + j ≤ 29 ∧ i < 30 then fiveE (fun z => cf k j z i) B else 0

/-- The window polynomial of `Q` at `B`, guarded. -/
def qyG (qf : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ) : ℕ → ℕ → ℕ → ℕ := fun i h m =>
  if i + h ≤ 29 ∧ m < 5 then fiveE (fun a => qf i h a m) B else 0

theorem ayEval_eq (cf qf : ℕ → ℕ → ℕ → ℕ → ℕ) (k h m B : ℕ) (hkh : k + h ≤ 29) (hm : m < 5) :
    ayEval cf qf k h m B = ayE (pyG cf B) (qyG qf B) k h m := by
  unfold ayEval ayE
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  rw [List.mem_range] at hj
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  rw [List.mem_range] at hi
  unfold pyG qyG
  rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, hm⟩]

/-- A guarded lookup in a table by three indices, the first two with sum at most 29. -/
def t3 (T : List (List (List ℕ))) (n : ℕ) : ℕ → ℕ → ℕ → ℕ := fun k j i =>
  if k + j ≤ 29 ∧ i < n then List.getD (List.getD (List.getD T k []) j []) i 0 else 0

noncomputable def acS : ℕ → ℕ → ℕ → ℕ → ℕ := fun k h m d =>
  if k + h ≤ 29 ∧ m < 5 then (AYp cfS qfS k h m).coeff d else 0

def acT (AYT : List (List (List ℕ))) : ℕ → ℕ → ℕ → ℕ → ℕ := fun k h m d =>
  if k + h ≤ 29 ∧ m < 5 then dg WY (List.getD (List.getD (List.getD AYT k []) h []) m 0) d else 0

/-! ### The series `rho` and the value -/

def rho : ℕ → ℤ
  | 0 => -1
  | 1 => 1
  | 2 => 1
  | 3 => 3
  | 4 => 8
  | 5 => 27
  | 6 => 84
  | i => ((4 ^ i * 280000 / 1048576 : ℕ) : ℤ)

/-- The coefficients of the powers of the series `rho`, up to degree 29. -/
def polyRow : ℕ → List ℤ
  | 0 => 1 :: List.replicate 29 0
  | z + 1 => (List.range 30).map fun n => ((List.range (n + 1)).map fun i => (polyRow z).getD (n - i) 0 * rho i).sum

def cz (ac : ℕ → ℕ → ℕ → ℕ → ℕ) (k h m n : ℕ) : ℤ :=
  ((List.range 9).map fun d => (ac k h m d : ℤ) * (polyRow d).getD n 0).sum

/-- The numerator, signed. -/
def resZ (ac : ℕ → ℕ → ℕ → ℕ → ℕ) (k H : ℕ) : ℤ :=
  ((List.range (H + 1)).map fun h => ((List.range 5).map fun m =>
    if m ≤ H - h then
      cz ac k h m (H - h - m)
        * ((binom H h * binom (H - h) m * (H - h - m).factorial * Dd ^ (2 * (H - h)) : ℕ) : ℤ)
    else 0).sum).sum

def virtNumOf (ac : ℕ → ℕ → ℕ → ℕ → ℕ) (k H : ℕ) : ℕ := (resZ ac k H).toNat

def virtDen (k H : ℕ) : ℕ := 2025 ^ 2 * Dd ^ (2 * (k + H)) * 1020 ^ 5 * H.factorial

/-- The numerator of the seed. -/
noncomputable def virtNum (k H : ℕ) : ℕ := virtNumOf acS k H

/-- **The seed of the suffix fold.** -/
noncomputable def virt (k H : ℕ) : ℚ≥0 := (virtNum k H : ℚ≥0) / virtDen k H

/-! ### Checks -/

def pChk (AT : List (List Atom)) (PT : List (List (List ℕ))) (k h : ℕ) : Bool :=
  (List.range 5).all fun z =>
    decide (pEval (atT AT) k h z (2 ^ 600) = List.getD (List.getD (List.getD PT k []) h []) z 0)
      && decide (pEval (atT AT) k h z 1 < 2 ^ 600)

def qChk (PT : List (List (List ℕ))) (QT : List (List (List (List ℕ)))) (k : ℕ) : Bool :=
  (List.range (30 - k)).all fun h => (List.range 5).all fun z => (List.range 5).all fun m =>
    decide (Qf (cfT PT) k h z m = List.getD (List.getD (List.getD (List.getD QT k []) h []) z []) m 0)

/-- The window polynomials of `P` at `2^WY` and at 1 against two tables. -/
def pyChk (PT PY PY1 : List (List (List ℕ))) (k : ℕ) : Bool :=
  (List.range (30 - k)).all fun j => (List.range 30).all fun i =>
    decide (fiveE (fun z => cfT PT k j z i) (2 ^ WY) = List.getD (List.getD (List.getD PY k []) j []) i 0)
      && decide (fiveE (fun z => cfT PT k j z i) 1 = List.getD (List.getD (List.getD PY1 k []) j []) i 0)

/-- The window polynomials of `Q` at `2^WY` and at 1 against two tables. -/
def qyChk (QT : List (List (List (List ℕ)))) (QY QY1 : List (List (List ℕ))) (i : ℕ) : Bool :=
  (List.range (30 - i)).all fun h => (List.range 5).all fun m =>
    decide (fiveE (fun a => qfT QT i h a m) (2 ^ WY) = List.getD (List.getD (List.getD QY i []) h []) m 0)
      && decide (fiveE (fun a => qfT QT i h a m) 1 = List.getD (List.getD (List.getD QY1 i []) h []) m 0)

def aChk (PY PY1 QY QY1 AYT : List (List (List ℕ))) (k : ℕ) : Bool :=
  (List.range (30 - k)).all fun h => (List.range 5).all fun m =>
    decide (ayE (t3 PY 30) (t3 QY 5) k h m = List.getD (List.getD (List.getD AYT k []) h []) m 0)
      && decide (ayE (t3 PY1 30) (t3 QY1 5) k h m < 2 ^ WY)

def hvChk (AYT : List (List (List ℕ))) (Vs : List (List ℕ)) (k : ℕ) : Bool :=
  (List.range (30 - k)).all fun H =>
    decide (virtNumOf (acT AYT) k H * H.factorial * 2 ^ FV ≤ look Vs k H * 2 ^ (11 * H) * virtDen k H)

section Link

variable (LW : List (Word × ℕ)) (CT : List (List ℕ)) (AT : List (List Atom)) (PT : List (List (List ℕ)))
  (QT : List (List (List (List ℕ)))) (PY PY1 QY QY1 AYT : List (List (List ℕ)))
  (hLW : law = LW) (hCT : ∀ c < 81, cdfChunk LW c = List.getD CT c [])
  (hAT : ∀ m < 16, atoms (ctAt CT) LW m = List.getD AT m [])
  (hP : ∀ k < 30, ∀ h < 30 - k, pChk AT PT k h = true) (hQ : ∀ k < 30, qChk PT QT k = true)
  (hPY : ∀ k < 30, pyChk PT PY PY1 k = true) (hQY : ∀ i < 30, qyChk QT QY QY1 i = true)
  (hA : ∀ k < 30, aChk PY PY1 QY QY1 AYT k = true)

include hLW hCT hAT in
theorem atS_eq : atS = atT AT := by
  funext m
  unfold atS atT
  split_ifs with h
  · have hc : cdfC law = ctAt CT := funext (cdf_tab law CT (by rw [hLW]; exact hCT))
    rw [hc, hLW, hAT m h]
  · rfl

include hLW hCT hAT hP in
theorem cfS_eq : cfS = cfT PT := by
  funext k h z i
  unfold cfS cfT
  split_ifs with g
  · have h2 := hP k (by omega) h (by omega)
    unfold pChk at h2
    rw [List.all_eq_true] at h2
    have h3 := h2 z (List.mem_range.mpr g.2)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    rw [atS_eq LW CT AT hLW hCT hAT, coeff_of_eval _ 600 (by rw [eval_Pp]; exact h3.2), eval_Pp, h3.1]
  · rfl

include hLW hCT hAT hP hQ in
theorem qfS_eq : qfS = qfT QT := by
  funext k h z m
  unfold qfS qfT
  split_ifs with g
  · have h1 := hQ k (by omega)
    unfold qChk at h1
    rw [List.all_eq_true] at h1
    have h2 := h1 h (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h2
    have h3 := h2 z (List.mem_range.mpr g.2.1)
    rw [List.all_eq_true] at h3
    have h4 := of_decide_eq_true (h3 m (List.mem_range.mpr g.2.2))
    rw [cfS_eq LW CT AT PT hLW hCT hAT hP, h4]
  · rfl

include hPY in
theorem py_eq : pyG (cfT PT) (2 ^ WY) = t3 PY 30 ∧ pyG (cfT PT) 1 = t3 PY1 30 := by
  have key : ∀ k j i, k + j ≤ 29 ∧ i < 30 →
      fiveE (fun z => cfT PT k j z i) (2 ^ WY) = List.getD (List.getD (List.getD PY k []) j []) i 0
        ∧ fiveE (fun z => cfT PT k j z i) 1 = List.getD (List.getD (List.getD PY1 k []) j []) i 0 := by
    intro k j i g
    have h1 := hPY k (by omega)
    unfold pyChk at h1
    rw [List.all_eq_true] at h1
    have h2 := h1 j (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h2
    have h3 := h2 i (List.mem_range.mpr g.2)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    exact h3
  constructor
  · funext k j i
    unfold pyG t3
    split_ifs with g
    · exact (key k j i g).1
    · rfl
  · funext k j i
    unfold pyG t3
    split_ifs with g
    · exact (key k j i g).2
    · rfl

include hQY in
theorem qy_eq : qyG (qfT QT) (2 ^ WY) = t3 QY 5 ∧ qyG (qfT QT) 1 = t3 QY1 5 := by
  have key : ∀ i h m, i + h ≤ 29 ∧ m < 5 →
      fiveE (fun a => qfT QT i h a m) (2 ^ WY) = List.getD (List.getD (List.getD QY i []) h []) m 0
        ∧ fiveE (fun a => qfT QT i h a m) 1 = List.getD (List.getD (List.getD QY1 i []) h []) m 0 := by
    intro i h m g
    have h1 := hQY i (by omega)
    unfold qyChk at h1
    rw [List.all_eq_true] at h1
    have h2 := h1 h (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h2
    have h3 := h2 m (List.mem_range.mpr g.2)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    exact h3
  constructor
  · funext i h m
    unfold qyG t3
    split_ifs with g
    · exact (key i h m g).1
    · rfl
  · funext i h m
    unfold qyG t3
    split_ifs with g
    · exact (key i h m g).2
    · rfl

include hLW hCT hAT hP hQ hPY hQY hA in
theorem acS_eq : acS = acT AYT := by
  funext k h m d
  unfold acS acT
  split_ifs with g
  · have h1 := hA k (by omega)
    unfold aChk at h1
    rw [List.all_eq_true] at h1
    have h2 := h1 h (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h2
    have h3 := h2 m (List.mem_range.mpr g.2)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    obtain ⟨p1, p2⟩ := py_eq PT PY PY1 hPY
    obtain ⟨q1, q2⟩ := qy_eq QT QY QY1 hQY
    rw [cfS_eq LW CT AT PT hLW hCT hAT hP, qfS_eq LW CT AT PT QT hLW hCT hAT hP hQ,
      coeff_of_eval _ WY (by rw [eval_AYp, ayEval_eq _ _ _ _ _ _ g.1 g.2, p2, q2]; exact h3.2), eval_AYp,
      ayEval_eq _ _ _ _ _ _ g.1 g.2, p1, q1, h3.1]
  · rfl

include hLW hCT hAT hP hQ hPY hQY hA in
/-- **The seed bound** from the checks: the hypothesis `hv` of the suffix theorems. -/
theorem hv_of (Vs : List (List ℕ)) (hH : ∀ k < 30, hvChk AYT Vs k = true) (i h : ℕ) (hih : i + h ≤ 29) :
    virt i h * (h.factorial : ℚ≥0) ≤ (look Vs i h : ℚ≥0) * 2 ^ (11 * h) / 2 ^ FV := by
  have h1 := hH i (by omega)
  unfold hvChk at h1
  rw [List.all_eq_true] at h1
  have h2 := of_decide_eq_true (h1 h (List.mem_range.mpr (by omega)))
  rw [← acS_eq LW CT AT PT QT PY PY1 QY QY1 AYT hLW hCT hAT hP hQ hPY hQY hA] at h2
  have hd : (0 : ℚ≥0) < virtDen i h := by
    unfold virtDen Dd
    exact_mod_cast Nat.mul_pos (by positivity) (Nat.factorial_pos h)
  unfold virt virtNum
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hd (by positivity)]
  exact_mod_cast h2

end Link

#print axioms coeff_of_eval
#print axioms hv_of

/-- Generator of the tables (used only through `eval%`). -/
def seedGen : (List (Word × ℕ) × List (List ℕ) × List (List Atom) × List (List (List ℕ))
    × List (List (List (List ℕ)))) × List (List (List ℕ)) × List (List (List ℕ)) × List (List (List ℕ))
    × List (List (List ℕ)) × List (List (List ℕ)) :=
  let LW := law
  let CT := (List.range 81).map (cdfChunk LW)
  let AT := (List.range 16).map (atoms (ctAt CT) LW)
  let PT := (List.range 30).map fun k => (List.range (30 - k)).map fun h => (List.range 5).map fun z =>
    pEval (atT AT) k h z (2 ^ 600)
  let QT := (List.range 30).map fun k => (List.range (30 - k)).map fun h => (List.range 5).map fun z =>
    (List.range 5).map fun m => Qf (cfT PT) k h z m
  let py := fun B => (List.range 30).map fun k => (List.range (30 - k)).map fun j => (List.range 30).map fun i =>
    fiveE (fun z => cfT PT k j z i) B
  let qy := fun B => (List.range 30).map fun i => (List.range (30 - i)).map fun h => (List.range 5).map fun m =>
    fiveE (fun a => qfT QT i h a m) B
  let PY := py (2 ^ WY)
  let QY := qy (2 ^ WY)
  let AYT := (List.range 30).map fun k => (List.range (30 - k)).map fun h => (List.range 5).map fun m =>
    ayE (t3 PY 30) (t3 QY 5) k h m
  ((LW, CT, AT, PT, QT), PY, py 1, QY, qy 1, AYT)

open Lean Elab Command in
/-- `kernel_family pfx n P` states `pfx_i : P i` for `i < n`, each by `decide +kernel`, and collects
them as `pfx_all : ∀ i < n, P i`. -/
elab "kernel_family " pfx:ident n:num P:term:max : command => do
  for i in [0:n.getNat] do
    let name := mkIdent (pfx.getId.appendAfter s!"_{i}")
    elabCommand (← `(set_option maxRecDepth 100000 in
      theorem $name : $P $(quote i) := by beta_reduce; decide +kernel))
  let tacs ← (List.range n.getNat).toArray.mapM fun i => do
    let name := mkIdent (pfx.getId.appendAfter s!"_{i}")
    `(tactic| exact $name)
  elabCommand (← `(theorem $(mkIdent (pfx.getId.appendAfter "_all")) : ∀ i < $n, $P i := by
    intro i hi
    interval_cases i
    $[· $tacs:tactic]*))

open Lean Elab Command in
/-- `kernel_family2 pfx n P` states `pfx_i_j : P i j` for `i < n`, `j < n - i`, each by
`decide +kernel`, and collects them as `pfx_all : ∀ i < n, ∀ j < n - i, P i j`. -/
elab "kernel_family2 " pfx:ident n:num P:term:max : command => do
  let N := n.getNat
  for i in [0:N] do
    for j in [0:N - i] do
      let name := mkIdent (pfx.getId.appendAfter s!"_{i}_{j}")
      elabCommand (← `(set_option maxRecDepth 100000 in
        theorem $name : $P $(quote i) $(quote j) := by beta_reduce; decide +kernel))
    let tacs ← (List.range (N - i)).toArray.mapM fun j => do
      let name := mkIdent (pfx.getId.appendAfter s!"_{i}_{j}")
      `(tactic| exact $name)
    elabCommand (← `(theorem $(mkIdent (pfx.getId.appendAfter s!"_row{i}")) :
        ∀ j < $(quote (N - i)), $P $(quote i) j := by
      intro j hj
      interval_cases j
      $[· $tacs:tactic]*))
  let tacs ← (List.range N).toArray.mapM fun i => do
    let name := mkIdent (pfx.getId.appendAfter s!"_row{i}")
    `(tactic| exact $name)
  elabCommand (← `(theorem $(mkIdent (pfx.getId.appendAfter "_all")) : ∀ i < $n, ∀ j < $n - i, $P i j := by
    intro i hi
    interval_cases i
    $[· $tacs:tactic]*))

end Uniform2754.IncompleteSeedForm
