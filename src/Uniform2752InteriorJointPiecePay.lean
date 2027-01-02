import Uniform2752InteriorJointQuiet
import Uniform2752InteriorJointEntryFees

/-! JointPiecePay2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
open Uniform2752InteriorBandMatrix
noncomputable section
set_option autoImplicit false

def atKey (n h : ℕ) (m : Bool) (c j t : ℕ) (p : Pair) : Pair :=
  if c = n ∧ h = j ∧ t = m.toNat then p else ⟨0,0⟩

private theorem atGate (n h : ℕ) (m : Bool) (c j t : ℕ) {p : Pair} {a : Allowance}
    (pay : Fits p a) : Fits (atKey n h m c j t p) (gate n h m c j t a) := by
  unfold atKey gate
  split
  · exact pay
  · constructor <;> simp

def corePair (den : ℕ) (M : MatIn) (c j : ℕ) (x : List ℕ) : Pair :=
  let ab := Uniform2752InteriorBandMatrix.split mk M c j x
  ⟨scaled den (ab.1 * coreScale M j),scaled den (ab.2 * coreScale M j)⟩

/-- A canonical core row pays its own split exactly at the matching gate. -/
theorem coreExactPiece (den n h : ℕ) (m : Bool) (M : MatIn) (c j t : ℕ)
    (row : List ℕ) (ht : t ≤ 1) :
    Fits (atKey n h m c (min j M.l) t (corePair den M c j row))
      (localFee den n h m (coreParts mk M (c,j,t,row))) := by
  rw [coreFee den n h m M c j t row ht]
  apply atGate
  unfold corePair
  constructor <;> simp

theorem coreExactCoordinates (den n h : ℕ) (m : Bool) (M : MatIn) (c j t : ℕ)
    (row : List ℕ) (ht : t ≤ 1) :
    (atKey n h m c (min j M.l) t (corePair den M c j row)).left =
      (localFee den n h m (coreParts mk M (c,j,t,row))).left ∧
    (atKey n h m c (min j M.l) t (corePair den M c j row)).right =
      (localFee den n h m (coreParts mk M (c,j,t,row))).right := by
  simp only [coreFee den n h m M c j t row ht]
  unfold atKey gate corePair
  split_ifs <;> rfl

private theorem scaleMono (den s : ℕ) {x y : ℕ} (h : x ≤ y) :
    scaled den (x*s) ≤ scaled den (y*s) := by
  unfold scaled
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.mul_le_mul_right s h

theorem corePiece (den n h : ℕ) (m : Bool) (M : MatIn) (c j t : ℕ)
    (x y : List ℕ) (p : Pair) (ht : t ≤ 1)
    (hf : M.free ∈ [0,1,2,4,8]) (hd : required M &&& M.free = 0)
    (le : ∀ i, x.getD i 0 ≤ y.getD i 0) (pay : p.Below (corePair den M c j x)) :
    Fits (atKey n h m c (min j M.l) t p)
      (localFee den n h m (coreParts mk M (c,j,t,y))) := by
  rw [coreFee den n h m M c j t y ht]
  apply atGate
  have e := Exact.splitMono M (masks mk M c j) x y hf (Exact.masksLen mk M c j) hd le
  have l := pay.1.trans (scaleMono den (coreScale M j) e.1)
  have r := pay.2.trans (scaleMono den (coreScale M j) e.2)
  constructor
  · simpa only [add_zero] using l
  · simpa only [add_zero] using r
  · simpa only [add_zero] using add_le_add l r

theorem tailPiece (den n h : ℕ) (m : Bool) (M : MatIn) (c j t : ℕ)
    (terms : List (ℕ × ℕ)) (p : Pair) (ht : t ≤ 1)
    (hl : 0 ≤ p.left) (hr : 0 ≤ p.right)
    (pay : p.left+p.right ≤ scaled den (matrixCap M * tailEval M c terms)) :
    Fits (atKey n h m c j t p)
      (localFee den n h m (tailParts mk M (matrixCap M) (c,j,t,terms))) := by
  rw [tailFee den n h m M c j t terms ht]
  apply atGate
  constructor <;> dsimp <;> linarith

#print axioms corePiece
#print axioms coreExactPiece
#print axioms coreExactCoordinates
#print axioms tailPiece
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
