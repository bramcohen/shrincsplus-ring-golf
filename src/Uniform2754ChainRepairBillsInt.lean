import Uniform2754ChainRepairPairInt
import Uniform2754ChainRepairRegularInt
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

namespace Integers
open Paths _root_.Alias29 _root_.Alias29.CDF

open Visits
def firstOK (j : Fin 11) := ∀ k d,k+d<9 → gridOK (mode j 5 (k+d)) k d

structure Archive where
  fee40 : Profile
  fee36 : Sheet
  fee32 : Sheet
  fee28 : Sheet
  value32 : ℕ → ℕ
  value28 : ℕ → ℕ

structure Good (q z : ℕ) (A : Archive) : Prop where
  stage40 : upper40 A.fee40 q
  stage36 : upper36 A.fee40 A.fee36 q
  stage32 : ∀ k h,k+h≤q → total (tab q 8 q z A.fee36) k h ≤ A.fee32 k h
  stage28 : ∀ k h,k+h≤q → total (tab q 7 q z A.fee32) k h ≤ A.fee28 k h
  end32 : ∀ i≤q,alloc A.fee32 i≤A.value32 i
  end28 : ∀ i≤q,alloc A.fee28 i≤A.value28 i

theorem joinBills (q z n : ℕ) (k : Fin 3) (e : n≤q) (A : Archive)
    (keys : ready) (early : firstOK 7) (mid : firstOK 8) (h : Good q z A) :
    Plan.repairedCeiling q z n k 28 (census A.value28) ∧
    Plan.repairedCeiling q z n k 32 (census A.value32) := by
  have y := twoBills n q e A.fee40 A.fee36 keys h.stage40 h.stage36
  obtain ⟨P,G,u⟩ := regular n q e 8 (.inr rfl) q z A.fee36 A.fee32 mid h.stage32
  obtain ⟨D,F,v⟩ := regular n q e 7 (.inl rfl) q z A.fee32 A.fee28 early h.stage28
  exact ⟨receipt28 y u v (allocateBound _ _ n fun i hi => h.end28 i (le_trans hi e)),
    receipt32 y u (allocateBound _ _ n fun i hi => h.end32 i (le_trans hi e))⟩

def directTable (q z : ℕ) : Archive :=
  let E := canonical36
  let F := total (tab q 8 q z E)
  let H := total (tab q 7 q z F)
  ⟨canonical40,E,F,H,alloc F,alloc H⟩

theorem directGood (q z : ℕ) : Good q z (directTable q z) :=
  ⟨fun _ _ _ _ _ => le_rfl,fun _ _ _ => le_rfl,fun _ _ _ => le_rfl,
    fun _ _ _ => le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
#print axioms joinBills
#print axioms directGood

end Integers
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

