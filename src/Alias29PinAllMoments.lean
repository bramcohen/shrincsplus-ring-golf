import Alias29PinAllMasks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
theorem scaleMean8 {A : Type} [Fintype A] (w y : ℚ) (a b : A → ℚ) :
    avg (fun i => w*a i*b i*y)=w*avg (fun i => a i*b i)*y := by
  simp_rw [mul_assoc w (a _) (b _)]
  rw [avgRight,avgTimes]
def moment8 (k j u v : ℕ) (b : Fin 11) (m : Masks.Mask) :=
  avg fun a : Rank8 b =>
    let f := rate4 b.val a m
    select8 (partA8 f) (partB8 f) k u * select8 (partX8 f) (partY8 f) j v
def back8 (d i l : ℕ) (n : Masks.Mask) :=
  ∑ j ∈ range (l+1),∑ u ∈ range (i+1),∑ v ∈ range (j+1),
    ((l.choose j:ℚ)*moment8 i j u v 10 n) * terminalPrice8 d (u+v) (l-j)
theorem backEq8 (d i l : ℕ) (n : Masks.Mask) :
    avg (fun b : Rank8 10 => second8 d i l (rate4 10 b n)) = back8 d i l n := by
  simp only [secondSplit8,sumAvg8,back8]
  refine sum_congr rfl fun j _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  unfold moment8
  apply scaleMean8
def mix8 (k h : ℕ) (m n : Masks.Mask) :=
  ∑ j ∈ range (h+1),∑ u ∈ range (k+1),∑ v ∈ range (j+1),
    ((h.choose j:ℚ)*moment8 k j u v 9 m) * back8 (degree4 m+degree4 n) (u+v) (h-j) n
theorem mixEq8 (k h : ℕ) (m n : Masks.Mask) :
    component8 k h m n = mix8 k h m n := by
  simp only [component8,firstSplit8,sumAvg8,mix8]
  refine sum_congr rfl fun j _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [avgTimes,backEq8]
  unfold moment8
  apply scaleMean8
#print axioms mixEq8

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
