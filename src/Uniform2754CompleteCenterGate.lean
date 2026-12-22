import Uniform2754CompleteCylinderRenew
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

namespace Coins.Density
open Coins.Account Paired Wide.Repair.Hybrid
open PhysicalRanks
variable {n s B : ℕ} {c : Fin n → Account} {g : Fin n → List Act}
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected


def centeredAt (s B : ℕ) (C : Finset (Fin n)) (t : Tape) (x : Fin n → Seed) : Prop :=
  ∀ i ∈ C, (key s (x i)).1 = (goal B t).site s

def centerSlice (s B : ℕ) (C : Finset (Fin n)) (t : Tape) (S : Fin n → Finset Seed)
    (i : Fin n) :=
  (S i).filter fun a => i ∈ C → (key s a).1 = (goal B t).site s

def gate (s B : ℕ) (g : Fin n → List Act) (T K C : Finset (Fin n)) (v : DrawRanks n)
    (t : Tape) (u : Bonus n) (x : Fin n → Seed) :=
  if centeredAt s B C t x then test s B g T K v t u x else 0

theorem gateEq (s B : ℕ) (g : Fin n → List Act) (T K C : Finset (Fin n))
    (v : DrawRanks n) (t : Tape) (S : Fin n → Finset Seed) :
    renewCount B (Account.restrict (goal B t) s (centerSlice s B C t S) g) T K v t =
      avg (fun u => ∑ x ∈ Fintype.piFinset S, gate s B g T K C v t u x) := by
  have eq : Fintype.piFinset (centerSlice s B C t S) =
      (Fintype.piFinset S).filter (centeredAt s B C t) := by
    ext x
    simp only [Fintype.mem_piFinset,centerSlice,mem_filter,centeredAt]
    exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,
      fun h i => ⟨h.1 i,h.2 i⟩⟩
  simp only [renewEq,eq,sum_filter,gate]

theorem shiftCenter (s B : ℕ) (A C : Finset (Fin n)) (sub : C ⊆ A)
    (t : Tape) (y : Site) (x z : Fin n → Seed) (e : keys s x = shifted A y (keys s z)) :
    centeredAt s B C t (rebase s y ∘ x) ↔ centeredAt s B C t z := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have eq := congrFun e i
  simp only [keys,Function.comp_apply,shifted,if_pos (sub hi)] at eq
  simp only [Function.comp_apply,rebase,keyRestore,eq,add_sub_cancel_left]

theorem rebaseCenter (s B : ℕ) (C : Finset (Fin n)) (t t' : Tape) (x : Fin n → Seed) :
    centeredAt s B C t x ↔ centeredAt s B C t' (rebase s (displacement s B t t') ∘ x) := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  simp only [Function.comp_apply,rebase,keyRestore,displacement,sub_eq_iff_eq_add]
  rw [show (goal B t').site s + ((goal B t).site s - (goal B t').site s) =
    (goal B t).site s by abel]

#print axioms gateEq
#print axioms shiftCenter
#print axioms rebaseCenter
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
