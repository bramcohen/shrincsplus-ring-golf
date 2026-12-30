import HeavyLastRanges2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open GuardPower.Exchange PhysicalRanks Target.Owners Donor
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Tips
def At (P : ℤ → Prop) (x y : Site) :=
  ∃ z : ℤ, P z ∧ same (y.val : ℤ) ((x.val : ℤ)+z)

theorem shifted (x : Site) (d : ↥shifts) : At useful x (x+d.val) := by
  have mem := d.property
  simp only [shifts,mem_insert,mem_singleton] at mem
  unfold At useful same
  rw [Fin.val_add]
  have h : d.val.val = 512 ∨ d.val.val = 1537 ∨ d.val.val = 513 ∨
      d.val.val = 1536 ∨ d.val.val = 1024 ∨ d.val.val = 1025 := by
    rcases mem with h|h|h|h|h|h <;> rw [h] <;> decide
  rcases h with h|h|h|h|h|h
  · exact ⟨512,by omega,by omega⟩
  · exact ⟨-512,by omega,by omega⟩
  · exact ⟨513,by omega,by omega⟩
  · exact ⟨-513,by omega,by omega⟩
  · exact ⟨1024,by omega,by omega⟩
  exact ⟨-1024,by omega,by omega⟩

theorem apart {x y : Site} (h : At safe x y) : ¬ At useful x y := by
  obtain ⟨v,hv,ev⟩ := h
  rintro ⟨z,hz,ez⟩
  apply disjoint hv (Or.inl hz)
  unfold same at *
  omega

def EndTip (x y : Site) :=
  ∃ v : ℤ, last v ∧ same (y.val : ℤ) (2*(x.val : ℤ)+v)

theorem parent {x y : Site} (b : Bool) (h : EndTip x (step y b)) : ¬ At blocked x y := by
  obtain ⟨v,hv,ev⟩ := h
  rintro ⟨z,hz,ez⟩
  apply disjoint_last hv hz b
  have mul : same (2*(y.val : ℤ)) (2*((x.val : ℤ)+z)) := by
    unfold same at ez ⊢
    rw [Int.mul_emod,ez,← Int.mul_emod]
  unfold same at *
  unfold step at ev
  change (((((2*y.val+b.toNat)%2049 : ℕ) : ℤ) % 2049) = (2*(x.val : ℤ)+v)%2049) at ev
  omega

end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.shifted
#print axioms MarkerTerms.Tips.apart
#print axioms MarkerTerms.Tips.parent
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
