import Alias29PinAllMatrix
import Alias29PinAllCdf
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
set_option maxHeartbeats 6000000
def slots8 (r : Run) : ℕ := 2^(4-(min r.finalBit8 4-min r.first8 4))
theorem slotsEq8 (r : Run) : (slots8 r : ℚ)=16*halfBits8 r := by
  let n := min r.finalBit8 4-min r.first8 4
  have h : n≤4 := by unfold n;omega
  change ((2^(4-n):ℕ):ℚ)=16*(1/2^n)
  rw [Nat.cast_pow,Nat.cast_ofNat,←mul_div_assoc,eq_div_iff (by positivity),←pow_add,
      Nat.sub_add_cancel h]
  norm_num
def amount4 (b : ℕ) (x : Fin (radix b)) (m : Masks.Mask) (r : Run) :=
  slots8 r * oneCount b (.plain r) (testRank b x m)
def rate4 (b : ℕ) (x : Fin (radix b)) (m : Masks.Mask) (r : Run) :=
  (amount4 b x m r:ℚ)/(16*radix b)
theorem rateEq4 (b : ℕ) (x : Fin (radix b)) (m : Masks.Mask) (r : Run) :
    rate4 b x m r = ratio4 b r x m := by
  rw [rate4,amount4,Nat.cast_mul,slotsEq8,ratio4,mul_assoc,mul_div_mul_left _ _ (by norm_num : (16:ℚ)≠0)]
  ring
theorem matrixCongr8 {f g u v : Run → ℚ}
    (h : ∀ r : Run,r.valid → f r=u r) (k : ∀ r : Run,r.valid → g r=v r)
    (c : Bool) (p : ℚ) : matrix8 c p f g = matrix8 c p u v := by
  have e (l : List Run) (hl : ∀ r ∈ l,r.valid) :
      l.map f=l.map u ∧ l.map g=l.map v :=
    ⟨List.map_congr_left (fun r hr => h _ (hl r hr)),List.map_congr_left (fun r hr => k _ (hl r hr))⟩
  obtain ⟨a,b⟩ := e still4 (by simp [still4,Run.valid])
  obtain ⟨d,i⟩ := e new4 (by simp [new4,Run.valid])
  obtain ⟨j,l⟩ := e thru4 (by simp [thru4,Run.valid])
  simp only [matrix8,partA8,partB8,partX8,partY8,a,b,d,i,j,l,
    h (.initial 4) le_rfl,k (.initial 4) le_rfl]
theorem kernelEq8 (g : Status) (B : Finset (Fin 8)) (a : Rank8 9) (b : Rank8 10) :
    kernel8 g B a b = matrix8 g.live (density g) (rate4 9 a (left8 B)) (rate4 10 b (right8 B)) := by
  rw [legEq8,matrixEq8 _ _ _ _ (dark8 B a b).1 (dark8 B a b).2]
  apply matrixCongr8
  · intro r hr;rw [rateEq4,leftEq8 B a hr]
  intro r hr;rw [rateEq4,rightEq8 B b hr]
#print axioms kernelEq8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
