import Uniform2752ChildRepairTree
import Uniform2752FitsFast

/-!
Statement and proofs; built in isolation before landing.

Child repair (CHECKLIST 1.3a) with an offset and a base PER LINE. This replaces the single shared
offset `k` of `Uniform2752.Reuse.linear` / `ChildRepair.linearK`. Parametric: no tables.

* `Reuse.linearL`: line `i` has its own offset `ks i` (`ks i 0 = ks i 1 = 0`), base `bs i` and overhead
  `d i` with `OverheadOK S C m (bs i) (ks i) (d i)`. Every checked grid point is then paid by one
  line. `Reuse.linear_of_linearL` recovers the shared form, `Reuse.linear`, with `ks i = k` and
  `bs i = b`.
* `ChildRepair.linearL`: the node lemma. From child tables `A`, `B`, line `i` passing
  `checkOff m (ks i)` on the child grid and `fitsK S m C (bs i) (ks i) (d i)`, and `rowsOKd`, the
  parent table `S :: expand 0 rs` is a `Table` of `join m C n l r`. `linearK_of_linearL` recovers
  `linearK`, so the zero-offset `linearZero` is also a corollary.
* `CertL`: tree certificates whose linear nodes carry offset groups. `lineG m C n extra gs ls gx rs l r`
  has groups `gs : List Grp`, each a base, an offset list and one overhead. Line `i` uses group
  `gx.getD i 0`. The overhead is checked once per group by `fitsF` (`Uniform2752FitsFast`, the fast
  exact form of `fitsK`), and the lines by `linesOK`, which walks the lines, their group indices and
  each offset list (`Line.checkOffL`, equal to `checkOff` by `Line.checkOffL_eq`).
  `CertL.sound` is the analogue of `Cert.sound`.
`S` is `Alias29.SearchCost.S`.
-/
set_option autoImplicit false

namespace Uniform2752.Reuse
open ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical
noncomputable section

/-- Every grid point of the checked sheet is paid by one of its lines, with a base `bs i`, an
offset `ks i` and an overhead `d i` for each line `i`. -/
theorem linearL {C m : ℕ} [NeZero m] (S : ℕ) (hS : 0 < S) (hc : 0 < C)
    (ls : List Line) (ks : ℕ → ℕ → ℕ) (bs : ℕ → ℕ)
    (k0 : ∀ i < ls.length, ∀ s, s < 2 → ks i s = 0)
    (c : ℕ → ℝ) (d : ℕ → ℕ) (extra n : ℕ) (rs : List PrefixRow)
    (pos : ∀ i < ls.length, 0 < (pick ls i).scale)
    (line : ∀ i < ls.length, LineOK S (pick ls i) (ks i) m C c)
    (overOK : ∀ i < ls.length, OverheadOK S C m (bs i) (ks i) (d i))
    (ok : rowsOKd S ls m d extra n 0 S rs = true) :
    ∀ j, 0 < j → j ≤ n → ∃ i < ls.length,
      (𝔼 h : Tape C (Fin m), c (reach h j)) ≤
        (((S :: expand 0 rs).getD j 0 - extra : ℕ) : ℝ) / S := by
  intro j hj hjn
  obtain ⟨_, _, i, hi, bill⟩ := (sheetD ok).2 j hj hjn
  refine ⟨i, hi, ?_⟩
  exact (envelopeK (C := C) (m := m) (T := j) (b := bs i) S hS hc hj (pick ls i) (pos i hi) (ks i)
    (k0 i hi) c (line i hi)).trans (Line.paidK hS (pos i hi) (overOK i hi j hj) bill)

/-- The shared offset and base of `linear` is the constant case of `linearL`. -/
theorem linear_of_linearL {C m b : ℕ} [NeZero m] (S : ℕ) (hS : 0 < S) (hc : 0 < C)
    (ls : List Line) (k : ℕ → ℕ) (k0 : ∀ i, i < 2 → k i = 0)
    (c : ℕ → ℝ) (d : ℕ → ℕ) (extra n : ℕ) (rs : List PrefixRow)
    (pos : ∀ i < ls.length, 0 < (pick ls i).scale)
    (line : ∀ i < ls.length, LineOK S (pick ls i) k m C c)
    (overOK : ∀ i < ls.length, OverheadOK S C m b k (d i))
    (ok : rowsOKd S ls m d extra n 0 S rs = true) :
    ∀ j, 0 < j → j ≤ n → ∃ i < ls.length,
      (𝔼 h : Tape C (Fin m), c (reach h j)) ≤
        (((S :: expand 0 rs).getD j 0 - extra : ℕ) : ℝ) / S :=
  linearL S hS hc ls (fun _ => k) (fun _ => b) (fun _ _ => k0) c d extra n rs pos line overOK ok

/-- `checkOff` with the offset as a list walked alongside the points (`k s` is the head). -/
def Line.checkOffL (m : ℕ) (l : Line) : List ℕ → Alias29.SearchCost.Pl → Bool
  | _, .nil => true
  | ks, .cons p g t => Nat.ble (g * l.scale + l.slope * m * ks.headD 0) (l.intercept + p * l.slope) &&
      l.checkOffL m ks.tail t

theorem Line.checkOffL_eq (m : ℕ) (l : Line) (ks : List ℕ) :
    ∀ (q : Alias29.SearchCost.Pl) (n : ℕ),
      l.checkOffL m (ks.drop n) q = l.checkOff m (fun s => ks.getD s 0) n q := by
  intro q
  induction q with
  | nil => intro n; rfl
  | cons p g t ih =>
    intro n
    rw [Line.checkOffL, Line.checkOff, headD_drop, tail_drop', ih (n + 1)]

#print axioms linearL
#print axioms linear_of_linearL
#print axioms Line.checkOffL_eq

end
end Uniform2752.Reuse

namespace Uniform2752.ChildRepair
open Uniform2752.Reuse
open Alias29.SearchCost (Tb cost grid lev full)
open ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500

/-- The node lemma with a base, an offset and an overhead per line. -/
theorem linearL {z : ℝ} {zn wt C n m extra : ℕ} {l r : Uniform2752.Trees.Shape}
    {A B : List ℕ} {ls : List Line} {rs : List PrefixRow}
    (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn)
    (a : Table z wt l A) (c : Table z wt r B)
    (hc : 0 < C) (ha : C < A.length) (hb : C < B.length) (hm : 0 < m)
    (ks : ℕ → ℕ → ℕ) (bs : ℕ → ℕ) (k0 : ∀ i < ls.length, ∀ s, s < 2 → ks i s = 0) (d : ℕ → ℕ)
    (fit : ∀ i < ls.length, fitsK Alias29.SearchCost.S m C (bs i) (ks i) (d i) = true)
    (app : ∀ i < ls.length, 0 < (pick ls i).scale ∧
      (pick ls i).checkOff m (ks i) 2 (grid Nat.mul zn C A B) = true)
    (rows : rowsOKd Alias29.SearchCost.S ls m d extra n 0 Alias29.SearchCost.S rs = true) :
    Table z wt (.join m C n l r) (Alias29.SearchCost.S :: expand 0 rs) := by
  have hS : 0 < Alias29.SearchCost.S := by norm_num [Alias29.SearchCost.S]
  have sp := Alias29.SearchCost.S_pos
  obtain ⟨mon, _⟩ := sheetD rows
  refine ⟨⟨mon, rfl⟩, .join a.2 c.2 ?_⟩
  intro j hj
  letI : NeZero m := ⟨hm.ne'⟩
  rw [stepEq]
  rcases Nat.eq_zero_or_pos j with e | ht
  · subst j
    have e : ∀ u : Tape C (Fin m), cost z A B (reach u 0) = 1 := by
      intro u
      rw [reach_zero]
      unfold cost
      rw [show (0 + 1) / 2 = 0 from rfl, a.1.2, c.1.2, div_self sp.ne', pow_zero]
      ring
    simp_rw [e]
    simp [ordinate, sp.ne']
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  obtain ⟨i, _, h⟩ := Uniform2752.Reuse.linearL Alias29.SearchCost.S hS hc ls ks bs k0 (cost z A B)
    d extra n rs (fun i hi => (app i hi).1)
    (fun i hi => lineOK_of_grid hz0 hn hc ha hb m (ks i) _ (app i hi).1 (app i hi).2)
    (fun i hi => fitsK_sound hm hS (fit i hi)) rows j ht hj
  refine h.trans ?_
  unfold ordinate
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) sp.le

/-- `linearK` (one offset `k`, one base `b`) is the constant case of `linearL`. -/
theorem linearK_of_linearL {z : ℝ} {zn wt C n m b extra : ℕ} {l r : Uniform2752.Trees.Shape}
    {A B : List ℕ} {ls : List Line} {rs : List PrefixRow}
    (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn)
    (a : Table z wt l A) (c : Table z wt r B)
    (hc : 0 < C) (ha : C < A.length) (hb : C < B.length) (hm : 0 < m)
    (k : ℕ → ℕ) (k0 : ∀ i, i < 2 → k i = 0) (d : ℕ → ℕ)
    (fit : ∀ i < ls.length, fitsK Alias29.SearchCost.S m C b k (d i) = true)
    (app : approvedOff m k (grid Nat.mul zn C A B) ls = true)
    (rows : rowsOKd Alias29.SearchCost.S ls m d extra n 0 Alias29.SearchCost.S rs = true) :
    Table z wt (.join m C n l r) (Alias29.SearchCost.S :: expand 0 rs) := by
  refine linearL hz hn a c hc ha hb hm (fun _ => k) (fun _ => b) (fun _ _ => k0) d fit ?_ rows
  intro i hi
  have mem : pick ls i ∈ ls := by
    unfold pick
    rw [← List.getElem_eq_getD (h := hi)]
    exact List.getElem_mem _
  have ok := List.all_eq_true.mp app _ mem
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok

/-! ### Certificates with offset groups -/

/-- An offset group: base, offset list (`k s = ks.getD s 0`) and the one overhead of its lines. -/
abbrev Grp := ℕ × List ℕ × ℕ

/-- The group of line `i`. -/
def grpOf (gs : List Grp) (gx : List ℕ) (i : ℕ) : Grp := gs.getD (gx.getD i 0) (0, [], 0)

/-- Per-node data of a lower tree, with offset groups at the linear nodes. -/
inductive CertL where
  | tip (n : ℕ) (A : List ℕ)
  | classic (b C n : ℕ) (vs : List ℕ) (l r : CertL)
  | lineG (m C n extra : ℕ) (gs : List Grp) (ls : List Line) (gx : List ℕ) (rs : List PrefixRow)
      (l r : CertL)

namespace CertL

def shape : CertL → Uniform2752.Trees.Shape
  | tip n _ => .leaf n
  | classic b C n _ l r => .join (2 ^ b) C n l.shape r.shape
  | lineG m C n _ _ _ _ _ l r => .join m C n l.shape r.shape

def table : CertL → List ℕ
  | tip _ A => A
  | classic _ _ _ vs _ _ => full 200 vs
  | lineG _ _ _ _ _ _ _ rs _ _ => Alias29.SearchCost.S :: expand 0 rs

/-- The node check; for a linear node, the size part and `fitsK` once per group. -/
def check (zn wt : ℕ) : CertL → Bool
  | tip n A => monB A && decide (A.getD 0 0 = Alias29.SearchCost.S) &&
      (List.range (n + 1)).all fun t => Nat.ble (zn ^ ((wt - 1) * t) * Alias29.SearchCost.S)
        (A.getD t 0 * Alias29.SearchCost.S ^ ((wt - 1) * t))
  | classic b C n vs l r => lev zn b C l.table r.table vs && decide (n < (full 200 vs).length)
  | lineG m C _ _ gs ls gx _ l r =>
      decide (0 < C) && decide (C < l.table.length) && decide (C < r.table.length) &&
      decide (0 < m) &&
      gs.all (fun g => decide (g.2.1.getD 0 0 = 0) && decide (g.2.1.getD 1 0 = 0) &&
        fitsF Alias29.SearchCost.S m C g.1 g.2.1 g.2.2)

/-- The lines with their group indices, walked together: each index names a group, each line has
positive scale and passes `checkOffL` with its group's offset list from grid point `2`. -/
def linesOK (m : ℕ) (gs : List Grp) (q : Alias29.SearchCost.Pl) : List Line → List ℕ → Bool
  | [], _ => true
  | l :: ls, g :: gx => decide (g < gs.length) && decide (0 < l.scale) &&
      l.checkOffL m ((gs.getD g (0, [], 0)).2.1.drop 2) q && linesOK m gs q ls gx
  | _ :: _, [] => false

/-- The lines of a linear node, each with the offset of its group. -/
def checkLines (zn : ℕ) : CertL → Bool
  | lineG m C _ _ gs ls gx _ l r => linesOK m gs (grid Nat.mul zn C l.table r.table) ls gx
  | _ => true

/-- The rows of a linear node, each line at the overhead of its group. -/
def checkRows : CertL → Bool
  | lineG m _ n extra gs ls gx rs _ _ =>
      rowsOKd Alias29.SearchCost.S ls m (fun i => (grpOf gs gx i).2.2) extra n 0
        Alias29.SearchCost.S rs
  | _ => true

def OK (zn wt : ℕ) : CertL → Prop
  | c@(tip _ _) => c.check zn wt = true
  | c@(classic _ _ _ _ l r) => c.check zn wt = true ∧ l.OK zn wt ∧ r.OK zn wt
  | c@(lineG _ _ _ _ _ _ _ _ l r) => c.check zn wt = true ∧ c.checkLines zn = true ∧
      c.checkRows = true ∧ l.OK zn wt ∧ r.OK zn wt

theorem linesOK_sound {m : ℕ} {gs : List Grp} {q : Alias29.SearchCost.Pl} :
    ∀ {ls : List Line} {gx : List ℕ}, linesOK m gs q ls gx = true → ∀ i < ls.length,
      gx.getD i 0 < gs.length ∧ 0 < (pick ls i).scale ∧
        (pick ls i).checkOff m (fun s => (grpOf gs gx i).2.1.getD s 0) 2 q = true
  | [], _, _ => fun i hi => by simp at hi
  | _ :: _, [], h => by simp [linesOK] at h
  | l :: ls, g :: gx, h => by
    simp only [linesOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hg, hp⟩, hc⟩, ht⟩ := h
    intro i hi
    cases i with
    | zero =>
      refine ⟨by simpa using hg, by simpa [pick] using hp, ?_⟩
      rw [← Line.checkOffL_eq]
      simpa [pick, grpOf] using hc
    | succ i =>
      have := linesOK_sound ht i (by simpa using hi)
      simpa [pick, grpOf] using this

theorem grpOf_mem {gs : List Grp} {gx : List ℕ} {i : ℕ} (h : gx.getD i 0 < gs.length) :
    grpOf gs gx i ∈ gs := by
  unfold grpOf
  rw [← List.getElem_eq_getD (h := h)]
  exact List.getElem_mem _

theorem sound {z : ℝ} {zn wt : ℕ} (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn) :
    ∀ c : CertL, c.OK zn wt → Table z wt c.shape c.table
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
  | lineG m C n extra gs ls gx rs l r, h => by
    simp only [OK] at h
    obtain ⟨hl, app, rows, okl, okr⟩ := h
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hl
    simp only [checkLines] at app
    simp only [checkRows] at rows
    obtain ⟨⟨⟨⟨hc, ha⟩, hb⟩, hm⟩, hg⟩ := hl
    have lok := linesOK_sound app
    have hS : 0 < Alias29.SearchCost.S := by norm_num [Alias29.SearchCost.S]
    have gok (i : ℕ) (hi : i < ls.length) := hg _ (grpOf_mem (lok i hi).1)
    refine linearL hz hn (sound hz hn l okl) (sound hz hn r okr) hc ha hb hm
      (fun i s => (grpOf gs gx i).2.1.getD s 0) (fun i => (grpOf gs gx i).1) ?_
      (fun i => (grpOf gs gx i).2.2) (fun i hi => fitsK_of_fitsF hm hS (gok i hi).2)
      (fun i hi => (lok i hi).2) rows
    intro i hi s hs
    interval_cases s
    · exact (gok i hi).1.1
    · exact (gok i hi).1.2

/-- The data of a `Cert.linear` node laid out as a `lineG` node with one group per line. This is a
definition only: no theorem relates `Cert.OK` to `CertL.OK`, and `CertL.check` has no `fits` fast
path for empty offsets (zero-offset trees use `Cert`). -/
def lin (m C n base extra : ℕ) (ks : List ℕ) (ls : List Line) (ds : List ℕ) (rs : List PrefixRow)
    (l r : CertL) : CertL :=
  lineG m C n extra ((List.range ls.length).map fun i => (base, ks, ds.getD i 0)) ls
    (List.range ls.length) rs l r

end CertL

#print axioms linearL
#print axioms linearK_of_linearL
#print axioms CertL.linesOK_sound
#print axioms CertL.grpOf_mem
#print axioms CertL.sound

end
end Uniform2752.ChildRepair
