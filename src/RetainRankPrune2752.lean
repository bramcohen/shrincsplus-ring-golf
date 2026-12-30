import RetainRankSlice2752

namespace RetainRankAxes2752
open Alias29.FastRows Alias29.PairLite Alias29.FastEnd
set_option autoImplicit false
set_option maxHeartbeats 500000

def Law (b : Nat) :=
  ∀ x y z w : Nat, x < 10 → y < 10 → z < 10 → w < 10 → fastMass b x y z w ≠ 0 →
    x ≤ cap b+1 ∧ y ≤ cap b+1 ∧ z ≤ cap b+1 ∧ w ≤ cap b+1 ∧
    (x ≤ cap b → y ≤ cap b → z ≤ cap b → w ≤ cap b → cnt b x y z w = 0)

theorem alive (b R x y z w : Nat)
    (low : x ≤ cap b → y ≤ cap b → z ≤ cap b → w ≤ cap b → cnt b x y z w = 0)
    (nz : center b R x y z w ≠ 0) :
    0 < x ∧ (x ≤ cap b → 0 < y) ∧ (x ≤ cap b → y ≤ cap b → 0 < z) ∧
    (x ≤ cap b → y ≤ cap b → z ≤ cap b → 0 < w) ∧
    ¬(x ≤ cap b ∧ y ≤ cap b ∧ z ≤ cap b ∧ w ≤ cap b) := by
  have h {i : Nat} (hi : i ≤ cap b) : ¬ cap b+1 ≤ i := by omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply Nat.pos_of_ne_zero; intro e
    exact nz (by simp [center, cnt, e, h (Nat.zero_le (cap b))])
  · intro hx
    apply Nat.pos_of_ne_zero; intro e
    exact nz (by simp [center, h hx, cnt, e, h (Nat.zero_le (cap b))])
  · intro hx hy
    apply Nat.pos_of_ne_zero; intro e
    exact nz (by simp [center, h hx, h hy, cnt, e, h (Nat.zero_le (cap b))])
  · intro hx hy hz
    apply Nat.pos_of_ne_zero; intro e
    exact nz (by simp [center, h hx, h hy, h hz, cnt, e, h (Nat.zero_le (cap b))])
  · rintro ⟨hx,hy,hz,hw⟩
    exact nz (by simp [center, h hx, h hy, h hz, h hw, low hx hy hz hw])

private theorem flag (a : Bool) (i : Nat) : a.toNat ≤ i ↔ (a = true → 0 < i) := by
  cases a <;> simp <;> omega

def pruned (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m d : Mask) :=
  reduced b (decide (0 < k)) (charge u b k n v R m) d

theorem pruned_eq (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m d : Mask)
    (law : Law b) : pruned u b k n v R m d = calcSum u b k n v R m d := by
  rw [← rank_eq, pruned, rank]
  apply reduced_eq
  intro x y z w hx hy hz hw hn
  have hp : fastMass b x y z w ≠ 0 := by
    intro he
    exact hn (by simp [charge, he])
  obtain ⟨a,c,e,g,low⟩ := law x y z w hx hy hz hw hp
  by_cases hk : 0 < k
  · have nz : center b R x y z w ≠ 0 := by
      intro he
      exact hn (by simp [charge, hk, he])
    obtain ⟨p,r,s,t,f⟩ := alive b R x y z w low nz
    simp only [survives, keep, nextBit, Bool.and_eq_true, decide_eq_true_eq,
      flag, Bool.not_eq_true', Bool.and_eq_false_iff]
    grind
  · simp [survives, keep, nextBit, hk, a, c, e, g]

def lastAxis (b : Nat) (d lead : Bool) (f : Nat → Int) :=
  if lead then if d then 0 else f (cap b+1)
  else splitAxis b d false f (f (cap b+1))

theorem lastAxis_eq (b : Nat) (d lead : Bool) (f : Nat → Int) :
    lastAxis b d lead f = run b d lead (fun g w => if g then 0 else f w) := by
  cases lead
  · rfl
  have h (n : Nat) : total (fun _ => 0) n = 0 := empty _ _ (fun _ _ => rfl)
  simp [lastAxis, run, splitAxis, h]

def shortRank (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m d : Mask) :=
  run b (d 0) (decide (0 < k)) fun a x => run b (d 1) a fun c y =>
    run b (d 2) c fun e z => lastAxis b (d 3) e (charge u b k n v R m x y z)

theorem shortRank_eq (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m d : Mask)
    (law : Law b) : shortRank u b k n v R m d = calcSum u b k n v R m d := by
  rw [← pruned_eq u b k n v R m d law]
  simp only [shortRank, lastAxis_eq, pruned, reduced]

end RetainRankAxes2752
