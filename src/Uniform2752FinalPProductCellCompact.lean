import Uniform2752FinalPProductCellCommon
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.CellCommon
theorem checkRange_self (lo : ℕ) (p : ℕ → Bool) : checkRange lo lo p = true := by
 simp [checkRange]
def CutsOK (p : ℕ → Bool) : ℕ → List ℕ → Prop
 | _, [] => True
 | lo, c :: cs => checkRange lo c p = true ∧ CutsOK p c cs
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
def PairBank.nav : PairBank → ℕ → ℕ → PairBank
 | t, 0, _ => t
 | .bit l r, k + 1, i => PairBank.nav (if i % 2 = 0 then l else r) k (i / 2)
 | _, _ + 1, _ => .empty
def PairBank.isEmpty : PairBank → Bool
 | .empty => true
 | _ => false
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
theorem PairBank.eq_build_of_navOK (f : ℕ → ℕ × ℕ) (d k n : ℕ) (t : PairBank)
  (hn : n = 2 ^ k) (hc : t.canonTop k = true)
  (h : PairBank.NavOK t k (fun i => PairBank.build f d i n) 0 n) :
  t = PairBank.build f (d + k) 0 1 := by
 refine PairBank.eq_build_of_nav f d k t 0 1 hc fun i hi => ?_
 rw [PairBank.navOK_get n 0 h i (Nat.zero_le i) (by omega), hn]
 simp
#print axioms checkRange_of_cuts
#print axioms PairBank.eq_build_of_navOK
end Uniform2754.ChainDetailed.Product.CellCommon
