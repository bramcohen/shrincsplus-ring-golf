import Alias29PinAllRanks
import Alias29PinAllDegree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
def wordTest8 (r : Run) (B : Finset (Fin 8)) (b : Fin 11) (s : ℕ)
    (x y : Rank8 b) :=
  ∀ i ∈ B, s ≤ i.val → i.val < s+4 →
    let t := 36+i.val
    let d := digitAt b.val x t
    ¬ d < (r.atSlot i.val).bid d (digitAt b.val y t)
theorem test8 (r : Run) (B : Finset (Fin 8)) (x y : Vector11) :
    clean8 r x B y = Masks.ind (wordTest8 r B 9 0 (x 9) (y 9)) *
      Masks.ind (wordTest8 r B 10 4 (x 10) (y 10)) := by
  have e : (∀ i ∈ B, ¬ Paths.ordinary x (36+i.val) <
      (r.atSlot i.val).bid (Paths.ordinary x (36+i.val)) (Paths.ordinary y (36+i.val))) ↔
      wordTest8 r B 9 0 (x 9) (y 9) ∧ wordTest8 r B 10 4 (x 10) (y 10) := by
    constructor
    · intro h
      constructor
      · intro i hi lo up
        have l : (36+i.val)/4=(9 : Fin 11).val := by change i.val < 4 at up;omega
        simpa only [ordinaryAt x _ _ l,ordinaryAt y _ _ l] using h i hi
      intro i hi lo up
      have l : (36+i.val)/4=(10 : Fin 11).val := by omega
      simpa only [ordinaryAt x _ _ l,ordinaryAt y _ _ l] using h i hi
    intro h i hi
    by_cases l : i.val < 4
    · rw [ordinaryAt x _ 9 (by omega),ordinaryAt y _ 9 (by omega)]
      exact h.1 i hi (by omega) l
    rw [ordinaryAt x _ 10 (by omega),ordinaryAt y _ 10 (by omega)]
    exact h.2 i hi (by omega) (by omega)
  unfold clean8 Masks.ind
  rw [e]
  split_ifs <;> simp_all
def rowTest8 (r : Run) (B : Finset (Fin 8)) (b : Fin 11) (s : ℕ) (x : Rank8 b) :=
  avg fun y => Masks.ind (wordTest8 r B b s x y)
theorem cleanEq8 (r : Run) (B : Finset (Fin 8)) (x : Vector11) :
    avg (clean8 r x B) = rowTest8 r B 9 0 (x 9) * rowTest8 r B 10 4 (x 10) := by
  rw [show clean8 r x B = _ from funext (test8 r B x),reduceRank8 (fun y z => Masks.ind (wordTest8 r B 9 0 (x 9) y) * Masks.ind (wordTest8 r B 10 4 (x 10) z))]
  simp only [avgTimes,avgRight,rowTest8]
#print axioms cleanEq8
def kernel8 (g : Status) (B : Finset (Fin 8)) (a : Rank8 9) (b : Rank8 10) : Series8 :=
  ∑ z ∈ choices8 g,AddMonoidAlgebra.single (deg8 z)
    (bits8 z.2.1 * (if z.1 then density g else 1) *
      (rowTest8 z.2.1 B 9 0 a * rowTest8 z.2.1 B 10 4 b))
def pairQuote8 (c : Fin 3 → ℕ) :=
  ∑ B : Finset (Fin 8),avg fun a => avg fun b =>
    total8 B (∏ i,kernel8 (rep8 i) B a b ^ c i)
theorem pairEq8 (g : H → Status) : endQuote g = pairQuote8 (count8 g) := by
  rw [threeEq8,reduced8,pairQuote8]
  apply sum_congr rfl
  intro B _
  rw [←reduceRank8 (fun a b => total8 B (∏ i,kernel8 (rep8 i) B a b ^ count8 g i))]
  simp only [series8,atom8,cleanEq8,kernel8]
#print axioms pairEq8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
