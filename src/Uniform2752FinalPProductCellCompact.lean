import Uniform2752FinalPProductCellCommon

/-!
Statement and proofs; built by the lead before landing.

Generic lemmas that let the per-cell Product step modules state their kernel checks compactly.
All of them are proved here once, with no per-cell content:
* `CutsOK p lo cs`, `cutsSorted` and `checkRange_of_cuts`: consecutive slices
  `[lo, c₁), [c₁, c₂), …` of `checkRange` give `checkRange lo (last cut) p`. This replaces the
  `checkRange_join` chains.
* `PairBank.nav t k i` (`NatBank.nav`): the subtree of `t` at depth `k` reached by the low `k`
  bits of `i`, read least significant bit first (the order of `PairBank.build`).
* `PairBank.canonTop t k` (`NatBank.canonTop`): the top `k` levels of `t` are `bit` nodes
  (`PairBank` also allows `empty`, but no `bit empty empty`), which is the shape `build` produces.
* `PairBank.eq_build_of_navOK` and `NatBank.eq_build_of_navOK`: a bank whose top is canonical and
  whose `2 ^ k` depth-`k` subtrees equal `build f d i (2 ^ k)` equals `build f (d + k) 0 1`.
  This replaces the per-cell `cBank_unfold`, the `mkBit` trees and the `pairBank_mkBit_eq` chains.
Namespace `Uniform2754.ChainDetailed.Product.CellCommon`.
Status of pieces: all declarations in this module are status (a) (zero open inputs).
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.CellCommon

/-! ### Slices of `checkRange` -/

theorem checkRange_self (lo : ℕ) (p : ℕ → Bool) : checkRange lo lo p = true := by
  simp [checkRange]

/-- Consecutive slices `[lo, c₁), [c₁, c₂), …` of `checkRange` all pass. -/
def CutsOK (p : ℕ → Bool) : ℕ → List ℕ → Prop
  | _, [] => True
  | lo, c :: cs => checkRange lo c p = true ∧ CutsOK p c cs

/-- The cut points are nondecreasing from `lo`. -/
def cutsSorted : ℕ → List ℕ → Bool
  | _, [] => true
  | lo, c :: cs => decide (lo ≤ c) && cutsSorted c cs

theorem le_getLastD_of_sorted : ∀ (cs : List ℕ) (c : ℕ), cutsSorted c cs = true → c ≤ cs.getLastD c
  | [], _, _ => le_rfl
  | d :: ds, c, h => by
      simp only [cutsSorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have := le_getLastD_of_sorted ds d h.2
      rw [List.getLastD_cons]
      omega

theorem checkRange_of_cuts {p : ℕ → Bool} :
    ∀ (cs : List ℕ) (lo : ℕ), cutsSorted lo cs = true → CutsOK p lo cs →
      checkRange lo (cs.getLastD lo) p = true
  | [], lo, _, _ => checkRange_self lo p
  | c :: cs, lo, hs, ⟨h0, hr⟩ => by
      simp only [cutsSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
      have ih := checkRange_of_cuts cs c hs.2 hr
      rw [List.getLastD_cons]
      exact checkRange_join hs.1 (le_getLastD_of_sorted cs c hs.2) h0 ih

/-! ### Subtrees of a `PairBank` -/

/-- The depth-`k` subtree reached by the low `k` bits of `i` (least significant first). -/
def PairBank.nav : PairBank → ℕ → ℕ → PairBank
  | t, 0, _ => t
  | .bit l r, k + 1, i => PairBank.nav (if i % 2 = 0 then l else r) k (i / 2)
  | _, _ + 1, _ => .empty

def PairBank.isEmpty : PairBank → Bool
  | .empty => true
  | _ => false

/-- The top `k` levels are `bit` nodes or `empty` subtrees, never a leaf, never `bit empty empty`. -/
def PairBank.canonTop : PairBank → ℕ → Bool
  | _, 0 => true
  | .empty, _ + 1 => true
  | .zero _ _, _ + 1 => false
  | .bit l r, k + 1 => !(l.isEmpty && r.isEmpty) && l.canonTop k && r.canonTop k

theorem PairBank.nav_empty : ∀ (k i : ℕ), PairBank.nav .empty k i = .empty
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem PairBank.canonTop_empty : ∀ (k : ℕ), PairBank.canonTop .empty k = true
  | 0 => rfl
  | _ + 1 => rfl

private theorem two_pow_succ' (k : ℕ) : 2 ^ (k + 1) = 2 * 2 ^ k := by ring

theorem PairBank.mkBit_of_ne {l r : PairBank} (h : (!(l.isEmpty && r.isEmpty)) = true) :
    PairBank.mkBit l r = .bit l r := by
  cases l <;> cases r <;> simp_all [PairBank.isEmpty, PairBank.mkBit]

theorem PairBank.eq_build_of_nav (f : ℕ → ℕ × ℕ) (d : ℕ) (k : ℕ) :
    ∀ (t : PairBank) (lo st : ℕ), t.canonTop k = true →
      (∀ i < 2 ^ k, t.nav k i = PairBank.build f d (lo + st * i) (st * 2 ^ k)) →
      t = PairBank.build f (d + k) lo st := by
  induction k with
  | zero =>
      intro t lo st _ h
      have := h 0 (by norm_num)
      simpa [PairBank.nav] using this
  | succ k ih =>
      intro t lo st hc h
      have hp := two_pow_succ' k
      have hL : ∀ (u : PairBank), (∀ i < 2 ^ k,
          PairBank.nav t (k + 1) (2 * i) = u.nav k i) → u.canonTop k = true →
          u = PairBank.build f (d + k) lo (2 * st) := by
        intro u hu huc
        refine ih u lo (2 * st) huc fun i hi => ?_
        rw [← hu i hi, h (2 * i) (by omega)]
        congr 1 <;> ring
      have hR : ∀ (u : PairBank), (∀ i < 2 ^ k,
          PairBank.nav t (k + 1) (2 * i + 1) = u.nav k i) → u.canonTop k = true →
          u = PairBank.build f (d + k) (lo + st) (2 * st) := by
        intro u hu huc
        refine ih u (lo + st) (2 * st) huc fun i hi => ?_
        rw [← hu i hi, h (2 * i + 1) (by omega)]
        congr 1 <;> ring
      have hb : PairBank.build f (d + (k + 1)) lo st =
          PairBank.mkBit (PairBank.build f (d + k) lo (2 * st))
            (PairBank.build f (d + k) (lo + st) (2 * st)) := rfl
      rw [hb]
      cases t with
      | empty =>
          have e1 := hL .empty (fun i _ => by rw [PairBank.nav_empty, PairBank.nav_empty])
            (PairBank.canonTop_empty k)
          have e2 := hR .empty (fun i _ => by rw [PairBank.nav_empty, PairBank.nav_empty])
            (PairBank.canonTop_empty k)
          rw [← e1, ← e2]
          rfl
      | zero a b => simp [PairBank.canonTop] at hc
      | bit l r =>
          simp only [PairBank.canonTop, Bool.and_eq_true] at hc
          obtain ⟨⟨hne, hlc⟩, hrc⟩ := hc
          have e1 := hL l (fun i _ => by
            simp only [PairBank.nav]
            rw [if_pos (by omega), show 2 * i / 2 = i by omega]) hlc
          have e2 := hR r (fun i _ => by
            simp only [PairBank.nav]
            rw [if_neg (by omega), show (2 * i + 1) / 2 = i by omega]) hrc
          rw [← e1, ← e2]
          exact (PairBank.mkBit_of_ne hne).symm

/-- The `n` subtrees `i, i + 1, …, i + n - 1` at depth `k` equal `g`. -/
def PairBank.NavOK (t : PairBank) (k : ℕ) (g : ℕ → PairBank) : ℕ → ℕ → Prop
  | _, 0 => True
  | i, n + 1 => t.nav k i = g i ∧ PairBank.NavOK t k g (i + 1) n

theorem PairBank.navOK_get {t : PairBank} {k : ℕ} {g : ℕ → PairBank} :
    ∀ (n i : ℕ), PairBank.NavOK t k g i n → ∀ j, i ≤ j → j < i + n → t.nav k j = g j
  | 0, _, _, j, h1, h2 => by omega
  | n + 1, i, ⟨h0, hr⟩, j, h1, h2 => by
      by_cases hj : j = i
      · subst hj; exact h0
      · exact PairBank.navOK_get n (i + 1) hr j (by omega) (by omega)

/-- A canonical bank whose `n = 2 ^ k` depth-`k` subtrees are `build f d i n` is `build f (d + k) 0 1`. -/
theorem PairBank.eq_build_of_navOK (f : ℕ → ℕ × ℕ) (d k n : ℕ) (t : PairBank)
    (hn : n = 2 ^ k) (hc : t.canonTop k = true)
    (h : PairBank.NavOK t k (fun i => PairBank.build f d i n) 0 n) :
    t = PairBank.build f (d + k) 0 1 := by
  refine PairBank.eq_build_of_nav f d k t 0 1 hc fun i hi => ?_
  rw [PairBank.navOK_get n 0 h i (Nat.zero_le i) (by omega), hn]
  simp

/-- Boolean check that subtrees `i, i + 1, ..., i + n - 1` at depth `k` equal `g`. -/
def PairBank.navEqRange (t : PairBank) (k : ℕ) (g : ℕ → PairBank) : ℕ → ℕ → Bool
  | _, 0 => true
  | i, n + 1 => decide (t.nav k i = g i) && PairBank.navEqRange t k g (i + 1) n

theorem PairBank.navEqRange_sound {t : PairBank} {k : ℕ} {g : ℕ → PairBank} :
    ∀ (n i : ℕ), PairBank.navEqRange t k g i n = true →
      ∀ j, i ≤ j → j < i + n → t.nav k j = g j
  | 0, _, _, j, h1, h2 => by omega
  | n + 1, i, h, j, h1, h2 => by
      simp only [PairBank.navEqRange, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hj : j = i
      · subst hj; exact h.1
      · exact PairBank.navEqRange_sound n (i + 1) h.2 j (by omega) (by omega)

theorem PairBank.navEqRange_append {t : PairBank} {k : ℕ} {g : ℕ → PairBank} :
    ∀ (m n i : ℕ), PairBank.navEqRange t k g i m = true →
      PairBank.navEqRange t k g (i + m) n = true →
      PairBank.navEqRange t k g i (m + n) = true
  | 0, n, i, _, h2 => by simpa using h2
  | m + 1, n, i, h1, h2 => by
      rw [Nat.succ_add]
      simp only [PairBank.navEqRange, Bool.and_eq_true] at h1 ⊢
      refine ⟨h1.1, ?_⟩
      have h2' : PairBank.navEqRange t k g (i + 1 + m) n = true := by
        simpa [Nat.add_assoc, Nat.add_comm 1 m] using h2
      exact PairBank.navEqRange_append m n (i + 1) h1.2 h2'

theorem PairBank.navEqRange_join4 {t : PairBank} {k : ℕ} {g : ℕ → PairBank}
    (i m : ℕ)
    (h0 : PairBank.navEqRange t k g i m = true)
    (h1 : PairBank.navEqRange t k g (i + m) m = true)
    (h2 : PairBank.navEqRange t k g (i + 2 * m) m = true)
    (h3 : PairBank.navEqRange t k g (i + 3 * m) m = true) :
    PairBank.navEqRange t k g i (4 * m) = true := by
  have h01 : PairBank.navEqRange t k g i (2 * m) = true := by
    simpa [Nat.two_mul] using PairBank.navEqRange_append m m i h0 h1
  have h23 : PairBank.navEqRange t k g (i + 2 * m) (2 * m) = true := by
    have h3' : PairBank.navEqRange t k g (i + 2 * m + m) m = true := by
      rw [show i + 2 * m + m = i + 3 * m by omega]; exact h3
    simpa [Nat.two_mul] using PairBank.navEqRange_append m m (i + 2 * m) h2 h3'
  have h0123 := PairBank.navEqRange_append (2 * m) (2 * m) i h01 h23
  rw [show 2 * m + 2 * m = 4 * m by omega] at h0123
  exact h0123

theorem PairBank.navEqRange_join8 {t : PairBank} {k : ℕ} {g : ℕ → PairBank}
    (i m : ℕ)
    (h0 : PairBank.navEqRange t k g i m = true)
    (h1 : PairBank.navEqRange t k g (i + m) m = true)
    (h2 : PairBank.navEqRange t k g (i + 2 * m) m = true)
    (h3 : PairBank.navEqRange t k g (i + 3 * m) m = true)
    (h4 : PairBank.navEqRange t k g (i + 4 * m) m = true)
    (h5 : PairBank.navEqRange t k g (i + 5 * m) m = true)
    (h6 : PairBank.navEqRange t k g (i + 6 * m) m = true)
    (h7 : PairBank.navEqRange t k g (i + 7 * m) m = true) :
    PairBank.navEqRange t k g i (8 * m) = true := by
  have a := PairBank.navEqRange_join4 i m h0 h1 h2 h3
  have b : PairBank.navEqRange t k g (i + 4 * m) (4 * m) = true :=
    PairBank.navEqRange_join4 (i + 4 * m) m h4
      (by rw [show i + 4 * m + m = i + 5 * m by omega]; exact h5)
      (by rw [show i + 4 * m + 2 * m = i + 6 * m by omega]; exact h6)
      (by rw [show i + 4 * m + 3 * m = i + 7 * m by omega]; exact h7)
  have ab := PairBank.navEqRange_append (4 * m) (4 * m) i a b
  rw [show 4 * m + 4 * m = 8 * m by omega] at ab
  exact ab


theorem PairBank.navEq4 {t : PairBank} {k : ℕ} {g : ℕ → PairBank} (i m : ℕ)
    (h0 : PairBank.navEqRange t k g i m = true := by decide +kernel)
    (h1 : PairBank.navEqRange t k g (i + m) m = true := by decide +kernel)
    (h2 : PairBank.navEqRange t k g (i + 2 * m) m = true := by decide +kernel)
    (h3 : PairBank.navEqRange t k g (i + 3 * m) m = true := by decide +kernel) :
    PairBank.navEqRange t k g i (4 * m) = true :=
  PairBank.navEqRange_join4 i m h0 h1 h2 h3

theorem PairBank.navEq8 {t : PairBank} {k : ℕ} {g : ℕ → PairBank} (i m : ℕ)
    (h0 : PairBank.navEqRange t k g i m = true := by decide +kernel)
    (h1 : PairBank.navEqRange t k g (i + m) m = true := by decide +kernel)
    (h2 : PairBank.navEqRange t k g (i + 2 * m) m = true := by decide +kernel)
    (h3 : PairBank.navEqRange t k g (i + 3 * m) m = true := by decide +kernel)
    (h4 : PairBank.navEqRange t k g (i + 4 * m) m = true := by decide +kernel)
    (h5 : PairBank.navEqRange t k g (i + 5 * m) m = true := by decide +kernel)
    (h6 : PairBank.navEqRange t k g (i + 6 * m) m = true := by decide +kernel)
    (h7 : PairBank.navEqRange t k g (i + 7 * m) m = true := by decide +kernel) :
    PairBank.navEqRange t k g i (8 * m) = true :=
  PairBank.navEqRange_join8 i m h0 h1 h2 h3 h4 h5 h6 h7

theorem PairBank.eq_build_of_navEqRange (f : ℕ → ℕ × ℕ) (d k n : ℕ) (t : PairBank)
    (hn : n = 2 ^ k) (hc : t.canonTop k = true)
    (h : PairBank.navEqRange t k (fun i => PairBank.build f d i n) 0 n = true) :
    t = PairBank.build f (d + k) 0 1 := by
  refine PairBank.eq_build_of_nav f d k t 0 1 hc fun i hi => ?_
  rw [PairBank.navEqRange_sound n 0 h i (Nat.zero_le i) (by omega), hn]
  simp

/-! ### Subtrees of a `NatBank` -/

def NatBank.nav : NatBank → ℕ → ℕ → NatBank
  | t, 0, _ => t
  | .bit l r, k + 1, i => NatBank.nav (if i % 2 = 0 then l else r) k (i / 2)
  | t, _ + 1, _ => t

/-- The top `k` levels are `bit` nodes. -/
def NatBank.canonTop : NatBank → ℕ → Bool
  | _, 0 => true
  | .zero _, _ + 1 => false
  | .bit l r, k + 1 => l.canonTop k && r.canonTop k

theorem NatBank.eq_build_of_nav (f : ℕ → ℕ) (d : ℕ) (k : ℕ) :
    ∀ (t : NatBank) (lo st : ℕ), t.canonTop k = true →
      (∀ i < 2 ^ k, t.nav k i = NatBank.build f d (lo + st * i) (st * 2 ^ k)) →
      t = NatBank.build f (d + k) lo st := by
  induction k with
  | zero =>
      intro t lo st _ h
      have := h 0 (by norm_num)
      simpa [NatBank.nav] using this
  | succ k ih =>
      intro t lo st hc h
      have hp := two_pow_succ' k
      cases t with
      | zero a => simp [NatBank.canonTop] at hc
      | bit l r =>
          simp only [NatBank.canonTop, Bool.and_eq_true] at hc
          have e1 : l = NatBank.build f (d + k) lo (2 * st) := by
            refine ih l lo (2 * st) hc.1 fun i hi => ?_
            have := h (2 * i) (by omega)
            simp only [NatBank.nav] at this
            rw [if_pos (by omega), show 2 * i / 2 = i by omega] at this
            rw [this]
            congr 1 <;> ring
          have e2 : r = NatBank.build f (d + k) (lo + st) (2 * st) := by
            refine ih r (lo + st) (2 * st) hc.2 fun i hi => ?_
            have := h (2 * i + 1) (by omega)
            simp only [NatBank.nav] at this
            rw [if_neg (by omega), show (2 * i + 1) / 2 = i by omega] at this
            rw [this]
            congr 1 <;> ring
          rw [e1, e2]
          rfl

def NatBank.NavOK (t : NatBank) (k : ℕ) (g : ℕ → NatBank) : ℕ → ℕ → Prop
  | _, 0 => True
  | i, n + 1 => t.nav k i = g i ∧ NatBank.NavOK t k g (i + 1) n

theorem NatBank.navOK_get {t : NatBank} {k : ℕ} {g : ℕ → NatBank} :
    ∀ (n i : ℕ), NatBank.NavOK t k g i n → ∀ j, i ≤ j → j < i + n → t.nav k j = g j
  | 0, _, _, j, h1, h2 => by omega
  | n + 1, i, ⟨h0, hr⟩, j, h1, h2 => by
      by_cases hj : j = i
      · subst hj; exact h0
      · exact NatBank.navOK_get n (i + 1) hr j (by omega) (by omega)

theorem NatBank.eq_build_of_navOK (f : ℕ → ℕ) (d k n : ℕ) (t : NatBank)
    (hn : n = 2 ^ k) (hc : t.canonTop k = true)
    (h : NatBank.NavOK t k (fun i => NatBank.build f d i n) 0 n) :
    t = NatBank.build f (d + k) 0 1 := by
  refine NatBank.eq_build_of_nav f d k t 0 1 hc fun i hi => ?_
  rw [NatBank.navOK_get n 0 h i (Nat.zero_le i) (by omega), hn]
  simp

#print axioms checkRange_of_cuts
#print axioms PairBank.eq_build_of_navOK
#print axioms NatBank.eq_build_of_navOK

end Uniform2754.ChainDetailed.Product.CellCommon
