import Uniform2752InteriorJointRunMarginal

/-! JointSupportedRuns2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
set_option exponentiation.threshold 512
open Short2755.Primary.RootGame.Alias29.Paths
noncomputable section
private theorem evAdd (B : Nat) (xs ys : List Atom) :
    evalAt B 0 (xs ++ ys) = evalAt B 0 xs + evalAt B 0 ys := by simp [evalAt,mass,emit]

theorem evToken (b : Nat) (a : Fin (radix b)) (B r : Nat) (hr : r ≤ 4) :
    evalAt B 0 (rankToken b a r) = ((16-2^r)+2^r*B)*radix b := by
  have deg : ∀ x ∈ rankToken b a r, x.2.1 ≤ 1 := by
    intro x hx
    obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp hx
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
    exact Bool.toNat_le _
  rw [singleEval _ _ _ deg,runMarginal b a r hr,Nat.add_mul]
  dsimp only
  ac_rfl
def zRun (s n : Nat) :=
  (List.range n).foldl (fun x j => if s.testBit j then x+2*2^j else x) 0
def xRun (s n : Nat) :=
  16*(List.range n).countP (fun j => s.testBit j) - zRun s n

theorem runs (M : MaskIn) (b : Nat) (a : Fin (radix b)) (B : Nat) :
    evalAt B 0 (alternatives M (rankToken b a)) =
      (xRun M.support 4 + zRun M.support 4 * B) * radix b := by
  let s := M.support
  let L := fun n => (List.range n).foldl (extend M (rankToken b a)) []
  have aux (n : Nat) (hn : n ≤ 4) :
      xRun s n + zRun s n = 16*(List.range n).countP (fun j => s.testBit j) ∧
      evalAt B 0 (L n) = (xRun s n + zRun s n * B) * radix b := by
    induction n with
    | zero => simp [xRun,zRun,L,evalAt,mass,emit]
    | succ n ih =>
      obtain ⟨t,e⟩ := ih (by omega)
      have h : 2*2^n ≤ 16 := Nat.le_trans (Nat.mul_le_mul_left 2
        (Nat.pow_le_pow_right (by decide) (show n ≤ 3 by omega))) (by decide)
      have l : L (n+1) = extend M (rankToken b a) (L n) n := by
        simp [L,List.range_succ,List.foldl_append]
      have z : zRun s (n+1) = if s.testBit n then zRun s n + 2*2^n else zRun s n := by
        simp [zRun,List.range_succ,List.foldl_append]
      have d : (List.range (n+1)).countP (fun j => s.testBit j) =
          (List.range n).countP (fun j => s.testBit j) + (if s.testBit n then 1 else 0) := by
        simp [List.range_succ,List.countP_append]
      rw [l,extend]
      change _ ∧ evalAt B 0 (if s.testBit n then L n ++ rankToken b a (n+1) else L n) = _
      cases hbit : s.testBit n with
      | false =>
        simp only [hbit,Bool.false_eq_true,if_false,Nat.add_zero] at z d
        have x : xRun s (n+1) = xRun s n := by unfold xRun; rw [z,d]
        simp only [x,z,d,Bool.false_eq_true,if_false,t,e,and_self]
      | true =>
        simp only [hbit,if_true] at z d
        have x : xRun s (n+1) = xRun s n + (16-2*2^n) := by
          unfold xRun; rw [z,d]; omega
        simp only [x,z,d,if_true,evAdd,e,evToken b a B _ hn,Nat.pow_succ']
        constructor
        · omega
        · simp only [Nat.add_mul]; ac_rfl
  exact (aux 4 (by decide)).2
#print axioms runs
#print axioms evToken
end
end Uniform2752InteriorBandCore.Exact
