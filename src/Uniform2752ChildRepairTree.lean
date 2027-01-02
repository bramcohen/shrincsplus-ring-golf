import Mathlib.Tactic.Eval
import Uniform2752ChildRepairNode
import Uniform2752ReuseGeo

/-!
Statement and proofs; built by the lead before landing.

Child repair (CHECKLIST 1.3a): a whole lower tree from per-node data. Parametric: no tables.

* `tips`: a leaf table `A` (monotone, `A_0 = S`, `zn^((wt-1) t) S ≤ A_t S^((wt-1) t)` for `t ≤ n`) is a
  `Table` of `leaf n` (port of the private `Ordinary.tips`).
* `classic`: a `lev zn b C A B vs` join (modulus `2^b`; `b = 0` is a `full` join) gives a `Table` of
  `join (2^b) C n l r` with table `full 200 vs` (port of the private `Ordinary.classic`, from main's
  `full_ok`, `cost_mono` and `Reuse.Ordinary.discrete`).
* `Cert`: per-node data of a tree (`tip`, `classic`, `linear` with offset list `ks` and per-line
  overheads `ds`), children as subtrees; `Cert.shape`, `Cert.table`.
* `Cert.check zn wt c`, and for a linear node also `Cert.checkLines zn c` and `Cert.checkRows c`: the
  Boolean checks of the node `c` alone (its children's tables are read, not checked); `Cert.OK zn wt c`:
  these at `c` and at every node below.
* `Cert.sound`: `1 ≤ z`, `z S ≤ zn` and `c.OK zn wt` give `Table z wt c.shape c.table`.
* Empty line lists: `approvedOff` is vacuous on `ls = []`, but the rows forbid it. Every row needs
  `ix < ls.length`, so `rowsOKd_nil_lines` shows that `ls = []` passes `checkRows` only with no rows
  and `n = 0`, where there is no step `1 ≤ j ≤ n` to pay. No nonemptiness hypothesis is needed.
A data module supplies the literals, one `decide +kernel` proof per check (one per tip or `lev` node,
three per linear node), and the `OK` proofs by anonymous constructors. `S` is `Alias29.SearchCost.S`. Namespace
`Uniform2752.ChildRepair`.
-/
set_option autoImplicit false

namespace Uniform2752.ChildRepair
open Uniform2752.Reuse
open Alias29.SearchCost (Tb cost grid lev full)
open ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical

def mkLine (a b c : ℕ) : Line := ⟨a, b, c⟩
def mkRow (a b c : ℕ) : PrefixRow := ⟨a, b, c⟩

instance : Lean.ToExpr Line where
  toExpr
    | ⟨a, b, c⟩ =>
      Lean.mkApp3 (Lean.mkConst ``mkLine) (Lean.mkRawNatLit a) (Lean.mkRawNatLit b) (Lean.mkRawNatLit c)
  toTypeExpr := Lean.mkConst ``Line

instance : Lean.ToExpr PrefixRow where
  toExpr
    | ⟨a, b, c⟩ =>
      Lean.mkApp3 (Lean.mkConst ``mkRow) (Lean.mkRawNatLit a) (Lean.mkRawNatLit b) (Lean.mkRawNatLit c)
  toTypeExpr := Lean.mkConst ``PrefixRow

def decB89 (s : String) : ℕ :=
  s.toList.foldl (fun a c => a * 89 + (let n := c.toNat; if n < 44 then n - 35 else if n < 92 then n - 37 else n - 38)) 0

def unzig (p z : ℕ) : ℕ :=
  if z % 2 = 0 then p + z / 2 else p - (z + 1) / 2

def decNDGo (p : ℕ) : List String → List ℕ
  | [] => []
  | s :: rest => let x := unzig p (decB89 s); x :: decNDGo x rest

def decND (s : String) : List ℕ :=
  if s == "" then [] else decNDGo 0 (s.splitOn ",")

def decLDGo (pa pb pc : ℕ) : List String → List Line
  | sa :: sb :: sc :: rest =>
      let a := unzig pa (decB89 sa); let b := unzig pb (decB89 sb); let c := unzig pc (decB89 sc)
      ⟨a, b, c⟩ :: decLDGo a b c rest
  | _ => []

def decLD (s : String) : List Line :=
  if s == "" then [] else decLDGo 0 0 0 (s.splitOn ",")

def decRDGo (pa pb pc : ℕ) : List String → List PrefixRow
  | sa :: sb :: sc :: rest =>
      let a := unzig pa (decB89 sa); let b := unzig pb (decB89 sb); let c := unzig pc (decB89 sc)
      ⟨a, b, c⟩ :: decRDGo a b c rest
  | _ => []

def decRD (s : String) : List PrefixRow :=
  if s == "" then [] else decRDGo 0 0 0 (s.splitOn ",")

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500

/-! ### Leaves -/

/-- Monotone list, as a Boolean. -/
def monB : List ℕ → Bool
  | a :: b :: t => Nat.ble a b && monB (b :: t)
  | _ => true

theorem monB_mon : ∀ (A : List ℕ), monB A = true → Alias29.SearchCost.Mon A
  | [], _ => fun i hi => by simp at hi
  | [_], _ => fun i hi => by simp at hi
  | a :: b :: t, h => by
    rw [monB, Bool.and_eq_true] at h
    have ih := monB_mon (b :: t) h.2
    intro i hi
    cases i with
    | zero => simpa using Nat.le_of_ble_eq_true h.1
    | succ i =>
      have := ih i (by simp at hi ⊢; omega)
      simpa using this

theorem tips {z : ℝ} {zn wt n : ℕ} {A : List ℕ} (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn)
    (h : Tb A)
    (paid : ∀ t ≤ n, zn ^ ((wt - 1) * t) * Alias29.SearchCost.S ≤
      A.getD t 0 * Alias29.SearchCost.S ^ ((wt - 1) * t)) :
    Table z wt (.leaf n) A := by
  refine ⟨h, .tip ?_⟩
  intro t ht
  have s := Alias29.SearchCost.S_pos
  have a := (le_div_iff₀ s).mpr hn
  refine (pow_le_pow_left₀ (zero_le_one.trans hz) a _).trans ?_
  rw [ordinate, div_pow, div_le_div_iff₀ (pow_pos s _) s]
  exact_mod_cast paid t ht

/-! ### `lev` joins -/

theorem classic {z : ℝ} {zn wt C n b : ℕ} {l r : Uniform2752.Trees.Shape} {A B vs : List ℕ}
    (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn)
    (a : Table z wt l A) (c : Table z wt r B)
    (ok : lev zn b C A B vs = true) (len : n < (full 200 vs).length) :
    Table z wt (.join (2 ^ b) C n l r) (full 200 vs) := by
  obtain ⟨⟨ca, cb⟩, mon, g, f⟩ := Alias29.SearchCost.full_ok hz hn a.1.1 c.1.1 a.1.2 c.1.2 ok
  refine ⟨⟨mon, g⟩, .join a.2 c.2 ?_⟩
  intro j hj
  haveI : NeZero (2 ^ b) := ⟨by positivity⟩
  rw [stepEq]
  exact (Uniform2752.Reuse.Ordinary.discrete (R := Fin (2 ^ b)) (cost z A B) j
    (Alias29.SearchCost.cost_mono hz a.1.1 c.1.1 ca cb)).trans (f j (hj.trans_lt len))

/-- With no lines, the rows check passes only for an empty row list and `n = p`
(`n = 0` from `p = 0`): each row needs `ix < ls.length = 0`. -/
theorem rowsOKd_nil_lines {S m extra n p y : ℕ} {d : ℕ → ℕ} {rs : List PrefixRow}
    (ok : rowsOKd S [] m d extra n p y rs = true) : rs = [] ∧ n = p := by
  cases rs with
  | nil => simp [rowsOKd] at ok; exact ⟨rfl, ok.symm⟩
  | cons r t => simp [rowsOKd] at ok

/-! ### Certificates -/

/-- `fitsK` is monotone in the overhead (it does not depend on the line). -/
theorem fitsK_mono {S m C b : ℕ} (hm : 0 < m) (hS : 0 < S) {k : ℕ → ℕ} {H H' : ℕ} (h : H ≤ H')
    (ok : fitsK S m C b k H = true) : fitsK S m C b k H' = true := by
  have sp : (0 : ℝ) < S := by exact_mod_cast hS
  refine (fitsK_iff hm hS k).mpr (((fitsK_iff hm hS k).mp ok).trans ?_)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) sp.le

/-- Per-node data of a lower tree. `linear`: modulus `m`, child cap `C`, output cap `n`, base `base`,
`extra`, least overhead `h0` (`fitsK` is checked once, at `h0`), offsets `ks` (`k s = ks.getD s 0`),
lines `ls`, per-line overheads `ds` (`d i = ds.getD i 0`, each at least `h0`), rows `rs`. -/
inductive Cert where
  | tip (n : ℕ) (A : List ℕ)
  | classic (b C n : ℕ) (vs : List ℕ) (l r : Cert)
  | linear (m C n base extra h0 : ℕ) (ks : List ℕ) (ls : List Line) (ds : List ℕ) (rs : List PrefixRow)
      (l r : Cert)

namespace Cert

def shape : Cert → Uniform2752.Trees.Shape
  | tip n _ => .leaf n
  | classic b C n _ l r => .join (2 ^ b) C n l.shape r.shape
  | linear m C n _ _ _ _ _ _ _ l r => .join m C n l.shape r.shape

def table : Cert → List ℕ
  | tip _ A => A
  | classic _ _ _ vs _ _ => full 200 vs
  | linear _ _ _ _ _ _ _ _ _ rs _ _ => Alias29.SearchCost.S :: expand 0 rs

/-- The check of one node; the children's tables are read, not checked. For a linear node this is
the size and overhead part (`fits` of main when there is no offset, else the exact `fitsK`); its
lines and rows are `checkLines` and `checkRows`, so that each is its own kernel check. -/
def check (zn wt : ℕ) : Cert → Bool
  | tip n A => monB A && decide (A.getD 0 0 = Alias29.SearchCost.S) &&
      (List.range (n + 1)).all fun t => Nat.ble (zn ^ ((wt - 1) * t) * Alias29.SearchCost.S)
        (A.getD t 0 * Alias29.SearchCost.S ^ ((wt - 1) * t))
  | classic b C n vs l r => lev zn b C l.table r.table vs && decide (n < (full 200 vs).length)
  | linear m C _ base _ h0 ks ls ds _ l r =>
      decide (0 < C) && decide (C < l.table.length) && decide (C < r.table.length) && decide (0 < m) &&
      decide (ks.getD 0 0 = 0) && decide (ks.getD 1 0 = 0) &&
      ((ks.isEmpty && fits Alias29.SearchCost.S m C base h0) ||
        fitsK Alias29.SearchCost.S m C base (fun s => ks.getD s 0) h0) &&
      ((List.range ls.length).all fun i => Nat.ble h0 (ds.getD i 0))

/-- The lines of a linear node on the child grid (`true` for other nodes). -/
def checkLines (zn : ℕ) : Cert → Bool
  | linear m C _ _ _ _ ks ls _ _ l r =>
      approvedOff m (fun s => ks.getD s 0) (grid Nat.mul zn C l.table r.table) ls
  | _ => true

/-- The rows of a linear node (`true` for other nodes). -/
def checkRows : Cert → Bool
  | linear m _ n _ extra _ _ ls ds rs _ _ =>
      rowsOKd Alias29.SearchCost.S ls m (fun i => ds.getD i 0) extra n 0 Alias29.SearchCost.S rs
  | _ => true

/-- The node checks hold at `c` and at every node below it. -/
def OK (zn wt : ℕ) : Cert → Prop
  | c@(tip _ _) => c.check zn wt = true
  | c@(classic _ _ _ _ l r) => c.check zn wt = true ∧ l.OK zn wt ∧ r.OK zn wt
  | c@(linear _ _ _ _ _ _ _ _ _ _ l r) => c.check zn wt = true ∧ c.checkLines zn = true ∧
      c.checkRows = true ∧ l.OK zn wt ∧ r.OK zn wt

theorem sound {z : ℝ} {zn wt : ℕ} (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn) :
    ∀ c : Cert, c.OK zn wt → Table z wt c.shape c.table
  | tip n A, h => by
    simp only [OK, check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at h
    obtain ⟨⟨hm, h0⟩, hp⟩ := h
    exact tips hz hn ⟨monB_mon A hm, h0⟩
      (fun t ht => Nat.le_of_ble_eq_true (hp t (by omega)))
  | classic b C n vs l r, h => by
    simp only [OK] at h
    obtain ⟨hl, okl, okr⟩ := h
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact Uniform2752.ChildRepair.classic hz hn (sound hz hn l okl) (sound hz hn r okr) hl.1 hl.2
  | linear m C n base extra h0 ks ls ds rs l r, h => by
    simp only [OK] at h
    obtain ⟨hl, app, rows, okl, okr⟩ := h
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, List.isEmpty_iff] at hl
    simp only [checkLines] at app
    simp only [checkRows] at rows
    obtain ⟨⟨⟨⟨⟨⟨⟨hc, ha⟩, hb⟩, hm⟩, k0⟩, k1⟩, fitc⟩, low⟩ := hl
    have hS : 0 < Alias29.SearchCost.S := by norm_num [Alias29.SearchCost.S]
    have fit : fitsK Alias29.SearchCost.S m C base (fun s => ks.getD s 0) h0 = true := by
      rcases fitc with ⟨he, hf⟩ | hf
      · subst he
        exact fitsK_zero hm hS hf
      · exact hf
    refine linearK (b := base) (extra := extra) hz hn (sound hz hn l okl) (sound hz hn r okr)
      hc ha hb hm (fun s => ks.getD s 0) ?_ (fun i => ds.getD i 0)
      (fun i hi => fitsK_mono hm hS (Nat.le_of_ble_eq_true (low i hi)) fit) app rows
    intro i hi
    interval_cases i
    · exact k0
    · exact k1

end Cert

#print axioms monB_mon
#print axioms tips
#print axioms classic
#print axioms fitsK_mono
#print axioms rowsOKd_nil_lines
#print axioms Cert.sound

end
end Uniform2752.ChildRepair
