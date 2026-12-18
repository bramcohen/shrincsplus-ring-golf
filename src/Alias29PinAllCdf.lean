import Alias29ContactsPairSignedCode
import Alias29PinAllJoin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
open _root_.Alias29.CDF
def clear4 (b : ℕ) (r : Run) (x y : Fin (radix b)) (m : Masks.Mask) :=
  ∀ i : Fin 4,m i=true → ¬ vec b x i < (r.atSlot i.val).bid (vec b x i) (vec b y i)
theorem clearIff4 (b : ℕ) (r : Run) (hr : r.valid) (x y : Fin (radix b)) (m : Masks.Mask) :
    clear4 b r x y m ↔ offerAt b (r.atom 1) y ≤ testRank b x m := by
  rw [offerIff,Paths.visits,Paths.sends,← forall_and]
  apply forall_congr'
  intro i
  rw [← r.capTest 1 hr i (cap b) (vec b y i) (testRank b x m i)]
  have h : vec b x i ≤ cap b := Paths.bounded b x _
  have k : vec b y i ≤ cap b := Paths.bounded b y _
  cases e : r.atSlot i.val <;> cases v : m i <;> simp [testRank,v,Event.bid] <;> omega
def ratio4 (b : ℕ) (r : Run) (x : Fin (radix b)) (m : Masks.Mask) :=
  halfBits8 r * ((oneCount b (.plain r) (testRank b x m):ℚ)/radix b)
theorem ratioEq4 (b : ℕ) (r : Run) (hr : r.valid) (x : Fin (radix b)) (m : Masks.Mask) :
    ratio4 b r x m = halfBits8 r * avg (fun y => Masks.ind (clear4 b r x y m)) := by
  rw [ratio4,countValue _ _ _ (testBound b x m)]
  simp only [avg,clearIff4 b r hr,Fintype.card_fin,Choice.run]
def left8 (B : Finset (Fin 8)) : Masks.Mask := fun i => decide (⟨i.val,by omega⟩ ∈ B)
def right8 (B : Finset (Fin 8)) : Masks.Mask := fun i => decide (⟨4+i.val,by omega⟩ ∈ B)
#print axioms ratioEq4
theorem leftEq8 (B : Finset (Fin 8)) (a : Rank8 9) {r : Run} (hr : r.valid) :
    firstFee8 B a r = ratio4 9 r a (left8 B) := by
  rw [firstFee8,ratioEq4 _ _ hr,rowTest8]
  congr 1
  apply congrArg avg
  funext y
  apply congrArg Masks.ind
  apply propext
  constructor
  · intro h i hi
    exact h ⟨i.val,by omega⟩ (of_decide_eq_true hi) (by omega) i.isLt
  intro h i hi _ u
  exact h ⟨i.val,u⟩ (decide_eq_true hi)
theorem rightEq8 (B : Finset (Fin 8)) (a : Rank8 10) {r : Run} (hr : r.valid) :
    secondFee8 B a r = ratio4 10 r a (right8 B) := by
  rw [secondFee8,ratioEq4 _ _ hr,lastTest8]
  congr 1
  apply congrArg avg
  funext y
  apply congrArg Masks.ind
  apply propext
  constructor
  · intro h i hi
    have z := h ⟨4+i.val,by omega⟩ (of_decide_eq_true hi) (by simp) (by simp;omega)
    simpa only [Nat.add_sub_cancel_left,show 36+(4+i.val)=4*10+i.val by omega,vec] using! z
  intro h i hi l u
  have e : 4+(i.val-4)=i.val := by omega
  have z := h ⟨i.val-4,by omega⟩ (by simp [right8,e,hi])
  simpa only [show 4*10+(i.val-4)=36+i.val by omega,vec] using! z
#print axioms rightEq8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
