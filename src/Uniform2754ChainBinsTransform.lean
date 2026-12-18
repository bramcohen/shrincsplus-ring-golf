import Uniform2754ChainBinsLow
import Uniform2754ChainMask
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory Uniform2754.ChainActive Uniform2754.ChainMask
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]

def asMask (r : Run) : Uniform2754.ChainMask.Route where
  test := univ.filter (Paths.select (r.atom 2))
  auto := univ.filter fun j => (r.atom 2).visit = j.val

theorem signalEq (b : ℕ) (r : Run) :
    signal (Paths.cap b) (Paths.vec b) (asMask r) = Paths.offerAt b (r.atom 2) := by
  funext z i
  simp [signal,asMask,Paths.offerAt]

theorem coveredEq (b : ℕ) (r : H → Run) (z : H → Fin (Paths.radix b)) :
    covered (Paths.cap b) (Paths.vec b) (fun j => asMask (r j)) z =
      Frame.outcome b r z := by
  unfold covered Uniform2754.ChainMask.count Frame.outcome admitted
  apply congrArg Finset.card
  apply filter_congr
  intro y _
  simp only [mem_univ,forall_true_left,signalEq,Paths.vec]
  try rfl

def choiceAt (u b : ℕ) (c : Kind) (a : Slot (choices u b c)) := (choices u b c).get a.val

def component (u b : ℕ) (c : Kind) (live : Bool) (t : Quad) : ℕ :=
  ∑ a : Slot (choices u b c), let x := choiceAt u b c a
    if decide (output x = .center) = live then
      Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b) (asMask x.run) t * unitCost false false 0 c x
    else 0

def marked (c : Kind) (x : Paired.Choice) (R : ℚ) :=
  (unitCost false false 0 c x:ℚ) * (if output x = .center then R else 1)

theorem localPair (u b : ℕ) (c : Kind) (t : Quad) (R : ℚ) :
    (∑ a : Slot (choices u b c),
      (Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b) (asMask (choiceAt u b c a).run) t : ℚ)
      * marked c (choiceAt u b c a) R) =
    component u b c false t + R*(component u b c true t:ℚ) := by
  unfold component
  simp only [Nat.cast_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases h : output (choiceAt u b c a) = .center <;>
    simp [h,marked] <;> ring

theorem marking (s : H → Kind) (r : H → Paired.Choice) (R : ℚ) :
    (∏ j, marked (s j) (r j) R) =
      ((∏ j, unitCost false false 0 (s j) (r j):ℕ):ℚ) *
       R^(population (fun j => output (r j)) .center) := by
  simp only [marked,prod_mul_distrib,Nat.cast_prod,population,←prod_filter,prod_const]

theorem groupedHist (u b : ℕ) (s : H → Kind) (R : ℚ) :
    (∑ i ∈ range (Fintype.card H + 1), (histAt u b s i:ℚ)*R^i) =
      ∑ t ∈ _root_.Alias29.Transform.box (top (Paths.cap b)),
       (Uniform2754.ChainMask.weight (Paths.cap b) (Paths.vec b) id t : ℚ) *
        ∏ j, ((component u b (s j) false t:ℚ) + R*(component u b (s j) true t:ℚ)) := by
  have e := Uniform2754.ChainMask.grouped (H:=H) (A:=fun j => Slot (choices u b (s j)))
    (Paths.cap b) (Paths.vec b) (fun z i => Paths.bounded b z _)
    (fun j a => asMask (choiceAt u b (s j) a).run)
    (fun j a => marked (s j) (choiceAt u b (s j) a) R) id
  simp_rw [localPair] at e
  refine Eq.trans ?_ e
  have z := histSum u b s _ rfl 1 (fun i => R^i)
  simp only [Nat.cast_one,div_one] at z
  rw [z]
  apply sum_congr rfl
  intro x _
  have a := coveredEq b (fun j => (runs x j).run)
  change _ = (∑ v : H → Fin (Paths.radix b),
    (covered (Paths.cap b) (Paths.vec b) (fun j => asMask (runs x j).run) v:ℚ)) *
    ∏ j, marked (s j) (runs x j) R
  simp only [a,marking,Nat.cast_mul,Nat.cast_sum]
  ring

#print axioms groupedHist
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
