import Uniform2754IncompleteGuardRound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteRows (Roots lowerNode upperNode)
open _root_.Uniform2754.IncompleteRows.RootGrid (roots)

def tier (n : ℕ) (x : ℚ≥0) :=
  if n = 8 then if x ≤ 1 then 2^128-59 else 2^64 else (2:ℕ)^192

theorem tierPos (n : ℕ) (x : ℚ≥0) : 0 < tier n x := by
  unfold tier
  split_ifs <;> decide

def grid : Roots where
  up n x := (roots (tier n x) (tierPos n x)).up n x
  sound n x hn := (roots (tier n x) (tierPos n x)).sound _ _ hn

theorem gridMono (n : ℕ) : Monotone (grid.up n) := by
  intro x y h
  by_cases e : tier n x = tier n y
  · simp only [grid]
    generalize_proofs p q
    have a := _root_.Uniform2754.IncompleteRows.RootGrid.mono (tier n x) p n h
    simpa only [e] using a
  have flat : n = 8 ∧ x ≤ 1 ∧ 1 < y := by
    unfold tier at e
    split_ifs at e <;> first | contradiction | exact ⟨by assumption,by assumption,lt_of_not_ge (by assumption)⟩ | order
  obtain ⟨rfl,l,u⟩ := flat
  refine le_trans (b:=1) ?_ ?_
  · have a : ((tier 8 x : ℕ) : ℚ≥0) / tier 8 x = 1 :=
      div_self (by exact_mod_cast (tierPos 8 x).ne')
    have z := _root_.Uniform2754.IncompleteRows.RootGrid.upper (tier 8 x) (tierPos 8 x) (i:=tier 8 x) (x:=x) (n:=8)
      (by decide) (by rw [a,one_pow];exact l)
    rwa [a] at z
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity)
  rw [one_pow]
  exact u.le.trans (grid.sound 8 y (by decide))

def marked (R : Roots) (a r i : ℕ) : ℚ := 2^(a-i) * lagPrice R r a i

def slotChord (R : Roots) (a r i : ℕ) :=
  let p := fun e => ((_root_.Uniform2754.IncompleteRows.price R a e i).2 : ℚ)
  let l := lowerNode r
  let b := upperNode r
  let w := 8*(r-1)-r*l
  let m := r*(b-l)
  marked R a r i ^ m ≤ p l ^ (m-w) * p b ^ w

structure Rates (R : Roots) : Prop where
  checked : ∀ a ≤ 8, ∀ r, 2 ≤ r → r ≤ 28 → ∀ i ≤ 9, slotChord R a r i
  later : ∀ a ≤ 8, ∀ r, 2 ≤ r → r ≤ 28 → ∀ i < 9, marked R a r (i+1) ≤ marked R a r i

theorem Rates.guard {R : Roots} (h : Rates R) : GuardTile.Checked R := by
  intro a ha r lo hi
  have v := h.later a (by omega) r lo (by omega) 0 (by decide)
  simp only [marked,Nat.sub_zero] at v
  have w := h.checked a (by omega) r lo (by omega) 0 (by decide)
  simpa only [slotChord,marked,Nat.sub_zero,GuardTile.amount,max_eq_left v] using w

/-- Eighteen signed differences for each of 27 degrees, and seventeen
adjacent steps. The same numbers cover all three terminal cuts. -/
structure Differences (R : Roots) : Prop where
  checked : ∀ a ≤ 8, ∀ r, 2 ≤ r → r ≤ 28 → ∀ i ≤ 9, a = 0 ∨ i = 0 → slotChord R a r i
  later : ∀ a ≤ 8, ∀ r, 2 ≤ r → r ≤ 28 → ∀ i < 9, a = 0 ∨ i = 0 →
    marked R a r (i+1) ≤ marked R a r i

theorem Differences.rates {R : Roots} (h : Differences R) : Rates R := by
  constructor
  · intro a ha r lo hi i le
    have v := h.checked (a-i) (by omega) r lo hi (i-a) (by omega) (by omega)
    simpa only [slotChord,marked,lagPrice,_root_.Uniform2754.IncompleteRows.price,
      show a-i-(i-a) = a-i by omega,show i-a-(a-i) = i-a by omega] using v
  intro a ha r lo hi i le
  have v := h.later (a-i) (by omega) r lo hi (i-a) (by omega) (by omega)
  simpa only [marked,lagPrice,show a-i-(i-a) = a-i by omega,show i-a-(a-i) = i-a by omega,
    show a-i-(i-a+1) = a-(i+1) by omega,show i-a+1-(a-i) = i+1-a by omega] using v

#print axioms Differences.rates
#print axioms gridMono
#print axioms Rates.guard
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
