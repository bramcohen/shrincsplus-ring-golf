import Alias29ContactsDrawAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Historical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The distinguished synthetic first bit is none. Other indices contain all
free target and helper directions, even across word boundaries. -/
def bit (b : Bool) (x : I → Bool) : Option I → Bool
  | none => b
  | some i => x i

def comparisons (b : Bool) (x : I → Bool) (i l : Option I) :=
  bit b x i == bit b x l

def reflectAll (b c : Bool) : (I → Bool) ≃ (I → Bool) where
  toFun x i := if b = c then x i else !(x i)
  invFun x i := if b = c then x i else !(x i)
  left_inv x := by funext i; by_cases e : b=c <;> simp [e]
  right_inv x := by funext i; by_cases e : b=c <;> simp [e]

theorem retained (b c : Bool) (x : I → Bool) :
    comparisons b ((reflectAll b c).symm x) = comparisons c x := by
  funext i l
  cases i <;> cases l <;> cases b <;> cases c <;>
    simp [comparisons,bit,reflectAll]

abbrev Tests (I : Type) := Option I → Option I → Bool

/-- One fixed starting bit costs nothing when only comparisons within the
remaining suffix survive. Any external parameters of P stay fixed. -/
theorem waive (b : Bool) (P : Tests I → ℚ) :
    (avg fun x => P (comparisons b x)) =
      avg (fun c => avg fun x => P (comparisons c x)) := by
  have eq (c : Bool) : (avg fun x => P (comparisons c x)) =
      avg (fun x => P (comparisons b x)) := by
    rw [avgCongr (reflectAll c b) (fun x => P (comparisons c x))]
    simp only [retained]
  simp_rw [eq]
  rw [avgConst]

variable {A : Type} [Fintype A]

/-- Actual and spare tails change owners as a pair. No new draw of
the same physical tail is used during the change. -/
def owners (inward : Bool) : A × A ≃ A × A :=
  if inward then Equiv.refl _ else Equiv.prodComm _ _

/-- The branch indicator can depend on every free direction but is fixed
before reading the independent pair of tails. A is a whole free tape.
The envelope must be common to both branches. In particular orientation
specific link discounts cannot be inferred from this lemma. -/
theorem exchange (b : Bool) (branch : (I → Bool) → Bool)
    (paid : (I → Bool) → A × A → ℚ) (bill : Tests I → A × A → ℚ)
    (bound : ∀ x z, paid x z ≤ bill (comparisons b x) (owners (branch x) z)) :
    (avg fun x => avg (paid x)) ≤
      avg (fun c => avg fun x => avg (bill (comparisons c x))) := by
  rw [←waive b (fun m => avg (bill m))]
  apply avgMono
  intro x
  rw [avgCongr (owners (branch x)) (paid x)]
  apply avgMono
  intro z
  simpa using bound x ((owners (branch x)).symm z)

#print axioms waive
#print axioms exchange
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Historical
