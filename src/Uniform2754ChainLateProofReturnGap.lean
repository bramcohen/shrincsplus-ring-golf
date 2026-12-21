import Uniform2754ChainLateProofVirgin

/-! Growth of a nonzero directed displacement before it can wrap. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover

def forward (x y : Site) := (y.val+2049-x.val)%2049

theorem advanceGap (x y : Site) (b c : Bool) (m : ℕ)
    (lo : 0 < forward x y) (hi : forward x y < m) (short : m*2 ≤ 2049) :
    0 < forward (Alias29.step x b) (Alias29.step y c) ∧
      forward (Alias29.step x b) (Alias29.step y c) < m*2 := by
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have hc : c.toNat ≤ 1 := by cases c <;> decide
  have add (v w : Site) : v.val + forward v w ≡ w.val [MOD 2049] := by
    unfold Nat.ModEq forward
    rw [Nat.add_mod_mod,show v.val+(w.val+2049-v.val) = w.val+2049 by omega,
      Nat.add_mod_right]
  let g := 2 * forward x y + c.toNat - b.toNat
  have hg : 0 < g ∧ g < m*2 := by unfold g; omega
  have step : (Alias29.step x b).val + g ≡ (Alias29.step y c).val [MOD 2049] := by
    have eq := ((add x y).mul_left 2).add_right c.toNat
    rw [show 2*(x.val+forward x y)+c.toNat = 2*x.val+b.toNat+g by unfold g; omega] at eq
    unfold Nat.ModEq at eq ⊢
    simp only [Alias29.step,Nat.mod_add_mod,Nat.mod_mod]
    exact eq
  have same := Nat.ModEq.add_left_cancel' _ ((add _ _).trans step.symm)
  rw [same.eq_of_lt_of_lt (Nat.mod_lt _ (by decide)) (hg.2.trans_le short)]
  exact hg

theorem growGap (x y : Path) (r s a : ℕ)
    (pos : 0 < a) (init : forward (x.site r) (y.site r) = a)
    (small : (a+1)*2^s ≤ 2049) :
    0 < forward (x.site (r+s)) (y.site (r+s)) ∧
      forward (x.site (r+s)) (y.site (r+s)) < (a+1)*2^s := by
  induction s with
  | zero => simp [init,pos]
  | succ s ih =>
    rw [pow_succ,←mul_assoc] at small ⊢
    have g := ih (by omega)
    rw [←Nat.add_assoc,Path.follows,Path.follows]
    exact advanceGap _ _ _ _ _ g.1 g.2 small

def distant (x y : Site) (D : ℕ) :=
  D ≤ 2049 ∧ (forward x y = 0 ∨ D ≤ forward x y) ∧
    (forward y x = 0 ∨ D ≤ forward y x)

def offsetAt (x y : Path) (r a : ℕ) :=
  forward (x.site r) (y.site r) = a ∨ forward (y.site r) (x.site r) = a

theorem ageRequired {x y : Path} {r t a D : ℕ} (rt : r ≤ t)
    (pos : 0 < a) (init : offsetAt x y r a) (far : distant (x.site t) (y.site t) D) :
    D < (a+1)*2^(t-r) := by
  by_contra! early
  have small := early.trans far.1
  rcases init with h | h
  · have g := growGap x y r (t-r) a pos h small
    rw [Nat.add_sub_of_le rt] at g
    have := far.2.1
    omega
  · have g := growGap y x r (t-r) a pos h small
    rw [Nat.add_sub_of_le rt] at g
    have := far.2.2
    omega

#print axioms ageRequired
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
