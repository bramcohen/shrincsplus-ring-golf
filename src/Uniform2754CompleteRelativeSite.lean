import Uniform2754CompleteShifted
import Uniform2754CompleteEnlarge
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
variable {s B : ℕ} {t t' : Tape} {x y : Seed}

theorem normalSub (a b : Site) (s : ℕ) : AnyCut.normal b s s a = a-b := by
  apply Fin.ext
  simp only [AnyCut.normal,siteAt,Nat.sub_self,Geometry.size,pow_zero,one_mul,Fin.sub_def]
  omega

def displacement (s B : ℕ) (t t' : Tape) := (goal B t).site s - (goal B t').site s

theorem targetTranslated (hs : s ≤ 36) (B : ℕ)
    (tail : ∀ i : Fin (46-s), t ⟨i.val,by omega⟩ = t' ⟨i.val,by omega⟩) :
    Translated s (displacement s B t t') (goal B t) (goal B t') := by
  apply translate
  · rw [normalSub,displacement,sub_sub_cancel]
  intro i hi
  exact (tail ⟨45-i,by omega⟩).symm

theorem seedTranslated (hs : s ≤ 36)
    (rel : (key s x).1 - (goal B t).site s = (key s y).1 - (goal B t').site s ∧
      (key s x).2 = (key s y).2) :
    Translated s (displacement s B t t') (play x) (play y) := by
  apply translate
  · rw [normalSub,displacement]
    calc
      _ = (key s y).1 - (goal B t').site s + (goal B t').site s := (sub_add_cancel _ _).symm
      _ = _ := by rw [← rel.1]; simp only [key]; abel
  intro i hi
  exact (congrFun rel.2 ⟨45-i,by omega⟩).symm

#print axioms seedTranslated
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
