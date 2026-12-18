import Uniform2754HighSourceGuardPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ) (hi : i<44)

theorem frontCap (g : List Cover.Tile) (f : Fin g.length ↪ Fin n)
    (lo : i+1≤34) (last : ∀ j, i+1+(g.get j).1 ≤ 34) :
    priceBoxes (roleRule k x i g hi f).yes ≤
      priceBoxes (frontRule k x i g hi f).yes * lastFactor n := by
  rw [splitRoles,priceBoxes,sum_mul]
  apply sum_le_sum
  intro H e
  have free := frontFree k x (fun _ => 34) i hi g f (fun _ => lo) last
    (fun j => (last j).trans (by decide)) H e
  have u := lastCost k H free x i
  rw [historyProb] at u
  exact u

def threeFront (n : ℕ) (g : List Cover.Tile) :=
  if h : g.length≤n then
    (n.descFactorial g.length:ℚ) *
      priceBoxes (frontRule k x i g hi (Fin.castLEEmb h)).yes
  else 0

theorem earlyThree (early : i<26) {h : ℕ} (hh : h≤11) (lo : 2≤h) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => ∑ g ∈ Cover.triples.toFinset, threeFront k y i hi n g * lastFactor n) := by
  refine le_trans (canonicalThree k i hi hh lo) ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro y
  apply sum_le_sum
  intro g m
  have last (j : Fin g.length) : i+1+(g.get j).1 ≤ 34 := by
    have bound : ∀ r ∈ Cover.triples, ∀ z ∈ r, z.1 ≤ 1 := by decide
    have b := bound g (List.mem_toFinset.mp m) _ (List.get_mem g j)
    omega
  unfold roleQuote threeFront
  split
  next fit =>
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (frontCap k y i hi _ _ (by omega) last) (by positivity)
  next => simp
#print axioms earlyThree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
