import Uniform2754IncompletePathAdvance
import Uniform2754IncompletePathInputs
import Uniform2754IncompletePathDigit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
namespace PathBill
open Paths
open _root_.Uniform2754.IncompletePath

def letter (i : ℕ) (b : Fin 11) (x : Fin (Paths.radix b.val)) : Fin 16 :=
  ⟨digitAt b.val x i, Nat.mod_lt _ (by decide : 0 < 16)⟩

def frequencyFee (i : ℕ) (b : Fin 11) :=
  (1 + ∑ j, digitMass (letter i b) j ^ 2) / 2

theorem pairEq (i : ℕ) (b : Fin 11) : pairFee i b = frequencyFee i b := by
  have inst : Nonempty (Fin (Paths.radix b.val)) :=
    ⟨⟨0,by unfold Paths.radix; split_ifs <;> decide⟩⟩
  exact orderMass (letter i b)

def SendChecks :=
  ∀ i : Fin 44, 0 < (send (i.val+1)).2 ∧
    frequencyFee i.val ⟨i.val/4,by omega⟩ ≤ val (send (i.val+1))

theorem SendChecks.rates (h : SendChecks) (n : ℕ) : SendRates n := by
  intro i hi
  obtain ⟨pos,fee⟩ := h ⟨i,hi⟩
  refine ⟨pos,fun j => ?_⟩
  rw [comparePrice hi j,pairEq]
  exact fee

#print axioms SendChecks.rates
end PathBill
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
