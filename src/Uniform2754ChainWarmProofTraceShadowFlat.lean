import Uniform2754ChainWarmProofTraceShadowLoop
import Uniform2754ChainWarmProofTraceShadowTable

namespace WarmCore.Intake.Shadow.Loop
open Finset AgePoly
set_option exponentiation.threshold 2048

def head (s p a b D B : ℕ) :=
  if s = 2 then
    Nat.mul (boundedWord p D) ((a*(1+2*B))^D)
  else
    add (fun r =>
      let c := pair r
      Nat.mul (boundedWord p (Nat.add (Layout.start s D) r))
        (AgePoly.term a b c (flag r) (Nat.sub D c) B))
      (2*min D 9+1)

theorem head_eq (P : Pages) {s k i g F G D : ℕ} (hs : 2 ≤ s) (hp : onPage k i g G)
    (hf : F ≤ min i 1) (hd : k+i+g+D ≤ 28) (a b B : ℕ) :
    head s (P s k i g F G) a b D B =
      headWord (fun c C => Cell.mk k i g c F G C) (tableWord P s)
        (decide (s = 2)) a b D B := by
  unfold onPage at hp
  unfold head headWord
  simp only [decide_eq_true_eq]
  split
  next he =>
    subst s
    have h : stored 2 k i g D F G 0 0 := by unfold stored; omega
    simp only [tableWord, if_pos h, Layout.position, Layout.start,
      if_pos (show 2 ≤ 2 by decide), Nat.add_zero]
    rfl
  next he =>
    rw [pairs]
    unfold productSum headSum
    apply sum_congr rfl
    intro c hc
    apply sum_congr rfl
    intro C hC
    simp only [mem_range] at hc hC
    have hh : C ≤ min c 1 := by omega
    have h : stored s k i g c F G C (D-c) := by unfold stored; omega
    simp only [pair_eq hh, flag_eq hh, tableWord, if_pos h, Layout.position,
      if_neg (show ¬ s ≤ 2 by omega), Nat.add_sub_of_le (show c ≤ D by omega)]
    rfl

def diag (s p a b U B : ℕ) :=
  add (fun v => Nat.mul (B^v) (Nat.mul (multiplier b v) (head s p a b (U-v) B)))

theorem diag_eq (P : Pages) {s k i g F G U : ℕ} (hs : 2 ≤ s) (hp : onPage k i g G)
    (hf : F ≤ min i 1) (hu : k+i+g+U ≤ 28) (a b M B : ℕ) :
    diag s (P s k i g F G) a b U B (M+1) =
      packet (fun c C => Cell.mk k i g c F G C) (tableWord P s)
        (decide (s = 2)) a b U M B := by
  rw [diag, add_eq, packet]
  apply sum_congr rfl
  intro v _
  rw [head_eq P hs hp hf (show k+i+g+(U-v) ≤ 28 by omega)]
  rfl

#print axioms diag_eq
end WarmCore.Intake.Shadow.Loop
