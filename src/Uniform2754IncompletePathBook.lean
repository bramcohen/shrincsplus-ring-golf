import Uniform2754IncompletePathScan
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

namespace Discount


def checks (q z u d t : ℕ) (a b : Steps) : Bool :=
  let n := min (min 2049 (reach z t)) (reach d (t+1))
  scan q t u 0 (reach u t) n a &&
    decide (q ≤ reach d t) && scan q t u (reach d t + 1) (reach d t - q) (reach u t) b

def Book (q z u d : ℕ) : Prop :=
  q ≤ reach u 46 ∧ reach z 45 ≤ reach u 45 ∧ reach u 45 + q ≤ reach d 45 ∧
  ∀ t, 1 ≤ t → t < 45 → ∃ a b, checks q z u d t a b = true

variable {q : ℕ} (p : Tapes (Fin q))

theorem covered {u d z : ℕ} (pos : 0 < q) (v : valid q z) (book : Book q z u d) (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 45) :
    (known p (46-n)).card ≤ bound u n ∧ (known p (46-n-1)).card ≤ bound d n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let t := 46-n
    have t0 : 1 ≤ t := by unfold t;omega
    have t1 : t ≤ 45 := by unfold t;omega
    have zt : (known p t).card ≤ reach z t := by
      unfold reach t
      rw [show 46-(46-n)=n by omega]
      exact globalCap p (Fintype.card_fin q).le v n hi
    have limits := stepLimits p t t0 t1
    change (known p t).card ≤ bound u n ∧ (known p (t-1)).card ≤ bound d n
    have switchIndex (w : ℕ) : bound w n = reach w t := by
      unfold reach t
      rw [show 46-(46-n)=n by omega]
    rw [switchIndex u,switchIndex d]
    by_cases eq : t = 45
    · rw [eq] at zt limits ⊢
      have a := zt.trans book.2.1
      have b := book.2.2.1
      exact ⟨a,by dsimp only at limits; omega⟩
    obtain ⟨a,b,ch⟩ := book.2.2.2 t t0 (by omega)
    simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at ch
    have prev (s : ℕ) (l : t < s) (r : s ≤ 45) :
        (known p s).card ≤ reach u s ∧ (known p (s-1)).card ≤ reach d s := by
      have y := ih (46-s) (by unfold t at l;omega) (by omega) (by omega)
      rw [show 46-(46-s)=s by omega] at y
      exact y
    have c := (prev (t+1) (by omega) (by omega)).2
    rw [Nat.add_sub_cancel] at c
    have small : (known p t).card ≤ 2049 := (card_le_univ _).trans (Fintype.card_fin _).le
    have old := fun j l r => (prev j l r).1
    have cur := screened p pos t0 book.1 old (Nat.zero_le _) _ a (le_min (le_min small zt) c) ch.1.1
    refine ⟨cur,?_⟩
    by_contra! bad
    have extra := screened p pos t0 book.1 old (show reach d t + 1 ≤ _ from bad) _ b cur ch.2
    dsimp only at limits
    omega

#print axioms covered
end Discount
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
