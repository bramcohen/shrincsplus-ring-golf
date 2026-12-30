import Uniform2752LargeFirstMatchCount

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Rank

def forcedMatches {n : ℕ} (f : Option (Fin 4)) (d : Fin (must f) → Draw n)
    (w : Fin 4 → Bool) : ℕ :=
  ∏ i, dirMatches (f.getD 0).succ (d i) w

theorem forced_count {n : ℕ} (f : Option (Fin 4)) (d : Fin (must f) → Draw n)
    (w : Fin 4 → Bool) :
    (univ.filter fun a : Fin 4 → Bool => ∀ i, (padForced f a d i).2 = w).card =
      if f.isSome then forcedMatches f d w else 16 := by
  cases f with
  | none =>
    have eq : (univ.filter fun a : Fin 4 → Bool => ∀ i, (padForced none a d i).2 = w) = univ := by
      ext a
      rw [mem_filter,and_iff_left_iff_imp]
      exact fun _ i => Fin.elim0 i
    rw [eq,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    rfl
  | some l =>
    let j : Fin (must (some l)) := ⟨0,Nat.zero_lt_one⟩
    have h (i : Fin (must (some l))) : i = j := by
      have hi : i.val < 1 := i.isLt
      exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi))
    have uniq : (univ : Finset (Fin (must (some l)))) = {j} := by
      ext i
      simp [h i]
    simp only [Option.isSome_some,if_true,forcedMatches,uniq,prod_singleton,Option.getD_some]
    refine Eq.trans ?_ (prefix_count l.succ (d j) w)
    refine same_card _ _ _ _ fun a => ⟨fun H => H j,fun H i => ?_⟩
    rw [h i]
    exact H

end Rank
namespace Rank

def forcedWord {q : ℕ} (dirs : Fin q → Fin 4 → Bool) (f : Option (Fin q)) :=
  (f.map dirs).getD (fun _ => false)

theorem forced_iff {q n : ℕ} (dirs : Fin q → Fin 4 → Bool) (f : Option (Fin q))
    (turn : Fin q → Fin 4) (a : Option (Fin 4)) (eq : f.map turn = a)
    (d : Fin (must a) → Draw n) (v : Fin 4 → Bool) :
    (∀ l, f = some l → ∀ j, (padForced a v d j).2 = dirs l) ↔
      ∀ j, (padForced a v d j).2 = forcedWord dirs f := by
  subst a
  cases f with
  | none => exact ⟨fun _ j => Fin.elim0 j,fun _ _ h => nomatch h⟩
  | some l =>
    constructor
    · exact fun h => h l rfl
    intro h i hi
    cases hi
    exact h

theorem pad_pair_count {n m : ℕ} {S : Miss} (x : Fin m → ↥S × Draw n)
    (w : Fin m → Fin 4 → Bool) (f : Option (Fin 4)) (d : Fin (must f) → Draw n)
    (t : Fin 4 → Bool) (P : Prop) :
    (univ.filter fun a : (Fin m → Fin 4 → Bool) × (Fin 4 → Bool) => P ∧
      (∀ i, (padDraw (x i).1.val.succ (a.1 i) (x i).2).2 = w i) ∧
      ∀ j, (padForced f a.2 d j).2 = t).card =
      if P then (∏ i, dirMatches (x i).1.val.succ (x i).2 (w i)) *
        (if f.isSome then forcedMatches f d t else 16) else 0 := by
  by_cases h : P
  · rw [if_pos h]
    refine Eq.trans ?_ ((pair_product
      (fun a : Fin m → Fin 4 → Bool => ∀ i, (padDraw (x i).1.val.succ (a i) (x i).2).2 = w i)
      (fun a : Fin 4 → Bool => ∀ j, (padForced f a d j).2 = t)).trans ?_)
    · exact same_card _ _ _ _ fun _ => and_iff_right h
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Eq.trans ?_ (additional_count x w)
      exact same_card _ _ _ _ fun _ => Iff.rfl
    refine Eq.trans ?_ (forced_count f d t)
    exact same_card _ _ _ _ fun _ => Iff.rfl
  simp [h]

end Rank
#print axioms Rank.forced_count
#print axioms Rank.forced_iff
#print axioms Rank.pad_pair_count
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
