import Uniform2754HighSourceOrderedEventSpecialRows
/-!
The table as rows of binary trees.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive.

`SpecialBuild` defined the table by direct recursion `tabAux m d e`; the kernel re-evaluates `tabAux` once per recursion path
(the argument expressions differ), so a row check explodes (176 s, 27.8 GB).  Here each date is a row of two trees
(`e = false, true`) with 4096 leaves, built once from the previous row; a lookup is `Tr.get 12 tree d` (12 steps) and each leaf is
one shared term, so the evaluation is linear in the number of entries.
* `Tr`, `Tr.get`, `Tr.ofFn`, `get_ofFn` : the tree of a function and its lookup.
* `rowAux m` : the row `m` steps below the top (`rowAux 0` is zero); `treeTab t d e` the entry; `tree_unfold` : the recursion of `ent`.
* `treeTab_ok` : `TabOK` for `treeTab` (pure reasoning), with the root factors `GamG` and `prodN`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

inductive Tr : Type
  | leaf : ℕ → Tr
  | node : Tr → Tr → Tr

def Tr.get : ℕ → Tr → ℕ → ℕ
  | 0, Tr.leaf v, _ => v
  | 0, Tr.node _ _, _ => 0
  | _ + 1, Tr.leaf _, _ => 0
  | k + 1, Tr.node l r, i => if i < 2 ^ k then Tr.get k l i else Tr.get k r (i - 2 ^ k)

def Tr.ofFn (f : ℕ → ℕ) : ℕ → ℕ → Tr
  | 0, o => Tr.leaf (f o)
  | k + 1, o => Tr.node (Tr.ofFn f k o) (Tr.ofFn f k (o + 2 ^ k))

theorem get_ofFn (f : ℕ → ℕ) : ∀ (k o i : ℕ), i < 2 ^ k → Tr.get k (Tr.ofFn f k o) i = f (o + i) := by
  intro k
  induction k with
  | zero =>
    intro o i hi
    have : i = 0 := by simpa using hi
    subst this
    simp [Tr.ofFn, Tr.get]
  | succ k ih =>
    intro o i hi
    simp only [Tr.ofFn, Tr.get]
    by_cases h : i < 2 ^ k
    · rw [if_pos h, ih o i h]
    · rw [if_neg h]
      have h2 : i - 2 ^ k < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      rw [ih (o + 2 ^ k) (i - 2 ^ k) h2]
      congr 1
      omega

/-- A row of the table: the trees for `e = false` and `e = true`. -/
def Row : Type := Tr × Tr

def Row.sel (R : Row) (e : Bool) : Tr := if e then R.2 else R.1

def Row.lookup (R : Row) (d : ℕ) (e : Bool) : ℕ := Tr.get 12 (R.sel e) d

def zeroRow : Row := (Tr.ofFn (fun _ => 0) 12 0, Tr.ofFn (fun _ => 0) 12 0)

def nextRow (D : ℕ) (ppN aN bN : ℕ → ℕ) (t : ℕ) (R : Row) : Row :=
  (Tr.ofFn (fun d => if d < 2049 then
      max (ent D ppN aN bN t R.lookup d false false) (ent D ppN aN bN t R.lookup d false true)
      else 0) 12 0,
   Tr.ofFn (fun d => if d < 2049 then
      max (ent D ppN aN bN t R.lookup d true false) (ent D ppN aN bN t R.lookup d true true)
      else 0) 12 0)

def rowAux (D : ℕ) (ppN aN bN : ℕ → ℕ) : ℕ → Row
  | 0 => zeroRow
  | m + 1 => nextRow D ppN aN bN (45 - m) (rowAux D ppN aN bN m)

def treeTab (D : ℕ) (ppN aN bN : ℕ → ℕ) (t d : ℕ) (e : Bool) : ℕ :=
  if t ≤ 45 then (rowAux D ppN aN bN (46 - t)).lookup d e else 0

section T
variable (D : ℕ) (ppN aN bN : ℕ → ℕ)

theorem kS'_congr (P : ℕ) (nx nx' : ℕ → Bool → ℕ) (h : ∀ d, d < 2049 → ∀ c, nx d c = nx' d c)
    (d : ℕ) (c : Bool) : kS' D P nx d c = kS' D P nx' d c := by
  unfold kS'
  rw [h _ (Nat.mod_lt _ (by norm_num)) c, h _ (Nat.mod_lt _ (by norm_num)) c]

theorem ent_congr (t : ℕ) (nx nx' : ℕ → Bool → ℕ) (h : ∀ d, d < 2049 → ∀ c, nx d c = nx' d c)
    (d : ℕ) (e c : Bool) : ent D ppN aN bN t nx d e c = ent D ppN aN bN t nx' d e c := by
  unfold ent
  rw [kS'_congr D (ppN t) nx nx' h d c]

theorem treeTab_next {t : ℕ} (ht : t ≤ 45) :
    ∀ d, d < 4096 → ∀ c, (rowAux D ppN aN bN (45 - t)).lookup d c = treeTab D ppN aN bN (t + 1) d c := by
  intro d hd c
  unfold treeTab
  by_cases h : t + 1 ≤ 45
  · rw [if_pos h]
    have : 46 - (t + 1) = 45 - t := by omega
    rw [this]
  · rw [if_neg h]
    have : t = 45 := by omega
    subst this
    simp only [rowAux, zeroRow, Row.lookup, Row.sel]
    cases c <;> simp [get_ofFn _ 12 0 d (by norm_num; omega)]

theorem tree_unfold {t : ℕ} (ht : t ≤ 45) {d : ℕ} (hd : d < 2049) (e : Bool) :
    treeTab D ppN aN bN t d e =
      max (ent D ppN aN bN t (treeTab D ppN aN bN (t + 1)) d e false)
          (ent D ppN aN bN t (treeTab D ppN aN bN (t + 1)) d e true) := by
  have h1 : treeTab D ppN aN bN t d e =
      (rowAux D ppN aN bN ((45 - t) + 1)).lookup d e := by
    unfold treeTab
    rw [if_pos ht]
    have : 46 - t = (45 - t) + 1 := by omega
    rw [this]
  rw [h1]
  show (nextRow D ppN aN bN (45 - (45 - t)) (rowAux D ppN aN bN (45 - t))).lookup d e = _
  have e1 : 45 - (45 - t) = t := by omega
  rw [e1]
  unfold nextRow Row.lookup Row.sel
  have hd' : d < 2 ^ 12 := by norm_num; omega
  have hcong : ∀ c, ent D ppN aN bN t (rowAux D ppN aN bN (45 - t)).lookup d e c =
      ent D ppN aN bN t (treeTab D ppN aN bN (t + 1)) d e c :=
    fun c => ent_congr D ppN aN bN t _ _
      (fun d' hd' c' => treeTab_next D ppN aN bN ht d' (by omega) c') d e c
  cases e
  · simp only [Bool.false_eq_true, if_false]
    rw [get_ofFn _ 12 0 d hd', zero_add, if_pos hd]
    rw [hcong false, hcong true]
  · simp only [if_true]
    rw [get_ofFn _ 12 0 d hd', zero_add, if_pos hd]
    rw [hcong false, hcong true]

end T

/-- The root factors for an arbitrary table. -/
def GamG (D : ℕ) (ppN : ℕ → ℕ) (tab : ℕ → ℕ → Bool → ℕ) (t : ℕ) : ℕ :=
  if 1 ≤ t ∧ t ≤ 45 then
    max (D ^ 4)
      (max (max (kS D ppN tab t (epsv false) false) (kS D ppN tab t (epsv false) true))
           (max (kS D ppN tab t (epsv true) false) (kS D ppN tab t (epsv true) true)))
  else D ^ 4

/-- `TabOK` for any table that satisfies the recursion of `ent` below date 46. -/
theorem tabOK_of_unfold (D : ℕ) (ppN aN bN : ℕ → ℕ) (tab : ℕ → ℕ → Bool → ℕ) (hD : 0 < D)
    (hu : ∀ t, t ≤ 45 → ∀ d, d < 2049 → ∀ e,
      tab t d e = max (ent D ppN aN bN t (tab (t + 1)) d e false)
                      (ent D ppN aN bN t (tab (t + 1)) d e true))
    (hend : ∀ t, 45 < t → ∀ d e, tab t d e = 0) :
    TabOK D tab aN bN ppN (GamG D ppN tab) := by
  have hD3 : 0 < D ^ 3 := by positivity
  have hD4 : 0 < D ^ 4 := by positivity
  have hge : ∀ t, t ≤ 45 → ∀ d, d < 2049 → ∀ e c : Bool,
      ent D ppN aN bN t (tab (t + 1)) d e c ≤ tab t d e := by
    intro t ht d hd e c
    rw [hu t ht d hd e]
    cases c
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨hD, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht d hd e c
    have h1 := hge t ht d hd e c
    have hk := le_ceil_div (kS D ppN tab t d c) (D ^ 3) hD3
    have h2 : (kS' D (ppN t) (tab (t + 1)) d c + D ^ 3 - 1) / D ^ 3 - D ≤ tab t d e :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h1
    have h3 : (kS' D (ppN t) (tab (t + 1)) d c + D ^ 3 - 1) / D ^ 3 ≤ tab t d e + D := by omega
    calc kS D ppN tab t d c
        ≤ D ^ 3 * ((kS D ppN tab t d c + D ^ 3 - 1) / D ^ 3) := hk
      _ ≤ D ^ 3 * (tab t d e + D) := Nat.mul_le_mul_left _ h3
  · intro t ht1 ht e
    have hd : epsv e < 2049 := by cases e <;> simp [epsv]
    have h1 := hge t ht (epsv e) hd e false
    have h2 : D + aN t ≤ ent D ppN aN bN t (tab (t + 1)) (epsv e) e false := by
      unfold ent
      refine le_trans ?_ (le_max_left _ _)
      refine le_trans ?_ (le_max_right _ _)
      rw [if_pos ⟨ht1, rfl⟩]
    exact le_trans h2 h1
  · intro t ht1 ht d hd e c hdd
    have h1 := hge t ht d hd e c
    have hk := le_ceil_div ((D + bN t) * kS D ppN tab t d c) (D ^ 4) hD4
    have h2 : ((D + bN t) * kS D ppN tab t d c + D ^ 4 - 1) / D ^ 4 ≤
        ent D ppN aN bN t (tab (t + 1)) d e c := by
      unfold ent
      refine le_trans ?_ (le_max_right _ _)
      rw [if_pos ⟨ht1, hdd⟩]
      exact le_rfl
    calc (D + bN t) * kS D ppN tab t d c
        ≤ D ^ 4 * (((D + bN t) * kS D ppN tab t d c + D ^ 4 - 1) / D ^ 4) := hk
      _ ≤ D ^ 4 * tab t d e := Nat.mul_le_mul_left _ (le_trans h2 h1)
  · intro t ht1 ht e c
    unfold GamG
    rw [if_pos ⟨ht1, ht⟩]
    cases e <;> cases c <;> simp only [le_max_iff, le_refl, true_or, or_true]
  · intro t
    unfold GamG
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · intro t ht d e
    exact hend t ht d e

theorem treeTab_ok (D : ℕ) (ppN aN bN : ℕ → ℕ) (hD : 0 < D) :
    TabOK D (treeTab D ppN aN bN) aN bN ppN (GamG D ppN (treeTab D ppN aN bN)) :=
  tabOK_of_unfold D ppN aN bN _ hD (fun t ht d hd e => tree_unfold D ppN aN bN ht hd e)
    (fun t ht d e => by unfold treeTab; rw [if_neg (by omega)])

/-- Product of the first `n` values, by recursion (kernel friendly). -/
def prodN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => prodN f n * f n

theorem prodN_eq (f : ℕ → ℕ) : ∀ n, prodN f n = ∏ s ∈ Finset.range n, f s := by
  intro n
  induction n with
  | zero => simp [prodN]
  | succ n ih => rw [Finset.prod_range_succ, prodN, ih]

#print axioms get_ofFn
#print axioms tree_unfold
#print axioms treeTab_ok
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
