import Uniform2754HighSourceOrbitRankPacked
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
namespace Digits
variable {X : Type} [Fintype X] (D : Digits X)

abbrev Old (X : Type) := (Fin 4 × X) ⊕ (Unit × X)
abbrev New (X : Type) := Fin 4 × ((X ⊕ X) ⊕ Old X)

def compiled (k n h : ℕ) (B M : WordMask) :=
  (∑ r ∈ range (k+1),∑ s ∈ range (n+1),
    if r+s=h then difference (fun A =>
      ((k.choose r:ℚ)*D.gone 0 A^(k-r)*D.kept 0 A^r) *
      ((n.choose s:ℚ)*D.arrivalGone B A^(n-s)*D.arrivalKept B A^s)) M
    else 0) / n.factorial

theorem compileEq (k n h : ℕ) (B M : WordMask) :
    D.compiled k n h B M = (D.centered 0).rankCoeff (D.arrived B) k n h M := by
  simp only [compiled,rankCoeff,difference,pairPrice,counts,centeredGone,centeredKept,
    arrivalGoneEq,arrivalKeptEq]

def clear {n : ℕ} (M : WordMask) (y : Fin n → New X) : Prop := ∀ i,allowed M (y i).1

theorem restricted {n : ℕ} (y : Fin n → New X) (M : WordMask) :
    (D.arrived M).laneMass y =
      if clear M y then (D.arrived ∅).laneMass y else 0 := by
  unfold laneMass
  split
  · rename_i e
    apply prod_congr rfl
    intro i _
    have p : allowed ∅ (y i).1 := by simp [allowed]
    simp only [arrived,mix,entryBit,p,e i,if_true]
  rename_i e
  unfold clear at e
  push Not at e
  obtain ⟨i,p⟩ := e
  exact prod_eq_zero (mem_univ i) (by simp [arrived,mix,entryBit,p])

theorem restrictedReceipt {k n : ℕ} (b : Population (Old X) (New X) k n) (M : WordMask) (h : ℕ) :
    (D.centered 0).rankReceipt (D.arrived M) h M b =
    if clear M b.2 then (D.centered 0).rankReceipt (D.arrived ∅) h M b else 0 := by
  unfold rankReceipt
  rw [restricted]
  split
  · rfl
  simp
#print axioms restrictedReceipt
end Digits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
