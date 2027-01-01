import HeavyNearCost2752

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

namespace Paid
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (k : Fin 3) (j : ℕ)

abbrev Slot := Σ _ : Fin 11, Fin 4

def date (p : Slot) := time p.1 p.2

theorem date_inj : Function.Injective date := by
  rintro ⟨z,i⟩ ⟨w,h⟩ he
  simp only [date,time] at he
  have ez : z = w := Fin.ext (by omega)
  have ei : i = h := Fin.ext (by omega)
  rw [ez,ei]

variable (a : Setting) (M : Fin 11 → Words.Mask)

def localSet (z : Fin 11) : Finset (Fin 4) :=
  ((a z).elim (M z) (M z).erase).filter fun i => time z i ≠ j

def dates : Finset ℕ := (univ.sigma (localSet j a M)).image date

theorem mem (z : Fin 11) (i : Fin 4) :
    time z i ∈ dates j a M ↔ i ∈ M z ∧ a z ≠ some i ∧ time z i ≠ j := by
  change date ⟨z,i⟩ ∈ dates j a M ↔ _
  have eq : date ⟨z,i⟩ ∈ dates j a M ↔ i ∈ localSet j a M z := by
    constructor
    · intro h
      obtain ⟨p,hp,e⟩ := mem_image.mp h
      rw [date_inj e] at hp
      exact (mem_sigma.mp hp).2
    exact fun h => mem_image.mpr ⟨⟨z,i⟩,mem_sigma.mpr ⟨mem_univ _,h⟩,rfl⟩
  rw [eq]
  cases e : a z <;> simp [localSet,e,ne_comm,and_assoc,and_left_comm,and_comm]

theorem valid {t : ℕ} (h : t ∈ dates j a M) : t < 44 ∧ t ≠ j := by
  have hh := h
  obtain ⟨⟨z,i⟩,_,rfl⟩ := mem_image.mp hh
  change time z i < 44 ∧ time z i ≠ j
  exact ⟨by unfold time; omega,((mem j a M z i).mp h).2.2⟩
end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.date_inj
#print axioms MarkerTerms.Paid.mem
#print axioms MarkerTerms.Paid.valid
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
