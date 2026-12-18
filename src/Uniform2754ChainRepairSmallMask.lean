import Uniform2754ChainRepairMomentTest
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


namespace Coins
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

def bits (a : ℕ) : Masks.Mask := fun i => decide (a / (2^i.val) % 2 = 1)

def maskNumber (m : Masks.Mask) : ℕ :=
  (if m 0 then 1 else 0)+(if m 1 then 2 else 0)+(if m 2 then 4 else 0)+(if m 3 then 8 else 0)
def maskFlags : Fin 16 ≃ Masks.Mask where
  toFun i := bits i.val
  invFun m := ⟨maskNumber m,by unfold maskNumber;split_ifs <;> decide⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def masks : Fin 16 ≃ Set4 := maskFlags.trans flags.symm

theorem flagged (n : Fin 16) : flag (masks n) = bits n.val := flags.apply_symm_apply (maskFlags n)

def subMask (s t : ℕ) := (s &&& t) == s
theorem subMaskOk : ∀ s t : Fin 16,subMask s.val t.val=true ↔ masks s⊆masks t := by
  decide +kernel

theorem sumMasks (g : Set4 → ℕ) :
    (∑ s : Set4,g s) = ∑ i : Fin 16,g (masks i) := (masks.sum_comp g).symm
#print axioms subMaskOk

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

