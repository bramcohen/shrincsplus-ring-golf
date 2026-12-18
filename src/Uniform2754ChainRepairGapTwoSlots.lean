import Uniform2754ChainRepairGapExactRegion
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
variable {g : ℤ} {h R : ℕ} {S : Finset Spot}
theorem spanHalf (hg : 0 < g) {z : Spot} (hz : z∈slotsHere g h) :
    2 * (slotWeight g h z:ℤ) ≤ g*size h := by
  obtain ⟨small,low,high⟩ := (slotsMem z).mp hz
  have eq : g*size h = 2*(g*size z.1)*size (h-z.1-1) := by
    have e := splitSize z.1 (h-z.1-1)
    rw [show z.1+(h-z.1-1+1)=h by omega] at e
    rw [e];ring
  have p := size_pos (h-z.1-1)
  have a : g*size z.1 ≥ 1 := by nlinarith [size_pos z.1]
  rw [eq,slotWeight]
  split
  · rw [one_mul,Int.toNat_of_nonneg (by omega)]
    nlinarith
  push_cast
  rw [Int.toNat_of_nonneg (by omega)]
  have b : 2 ≤ g*size z.1 := by omega
  nlinarith

theorem needsTwo (hg : 0 < g) (lg : 4*(R:ℤ) ≤ g*size h)
    (sub : S⊆slotsHere g h) (q : blockedBy g h R S) : 2 ≤ S.card := by
  obtain ⟨z,hz,x,hx,px⟩ := q 0 le_rfl (by omega)
  obtain ⟨w,hw,y,hy,py⟩ := q (g*size h-R) (by omega) (by omega)
  have ne : z ≠ w := by
    rintro rfl
    have bound := spanHalf hg (sub hz)
    have card := slotBound (sub hz)
    rw [slotInterval,Int.card_Ico] at card
    obtain ⟨_,xhi⟩ := mem_Ico.mp hx
    obtain ⟨ylo,_⟩ := mem_Ico.mp hy
    obtain ⟨xlo,_⟩ := mem_Ico.mp px
    obtain ⟨_,yhi⟩ := mem_Ico.mp py
    omega
  exact le_trans (by simp [ne] : 2 ≤ ({z,w}:Finset Spot).card)
    (card_le_card (insert_subset hz (singleton_subset_iff.mpr hw)))
#print axioms needsTwo
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

