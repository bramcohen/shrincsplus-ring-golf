import Uniform2754ChainRimHist
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack






def oneRank (u : ℕ) (b : Fin 11) (n : ℕ) (x : Masks.Mask)
    (bins rows size i : ℕ) :=
  if h : i < radix b.val then catalogueCheck u b n x bins rows size ⟨i,h⟩ else true

def slice (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => slice f a n && f (a+n)

def Valid (f : ℕ → Bool) (a b : ℕ) := ∀ i, a ≤ i → i < b → f i=true

theorem sliceValid {f : ℕ → Bool} {a n : ℕ} (h : slice f a n = true) :
    Valid f a (a+n) := by
  induction n with
  | zero => intro i hi hl;omega
  | succ n ih =>
    rw [slice,Bool.and_eq_true] at h
    intro i hi hl
    by_cases z : i=a+n
    · exact z.symm ▸ h.2
    exact ih h.1 i hi (by omega)

theorem Valid.next {f : ℕ → Bool} {a b c : ℕ} (h : Valid f a b) (k : Valid f b c) :
    Valid f a c := by
  intro i hi hl
  by_cases z : i < b
  · exact h i hi z
  exact k i (by omega) hl

theorem Valid.done {u : ℕ} {b : Fin 11} {n : ℕ} {x : Masks.Mask}
    {bins rows size : ℕ}
    (h : Valid (oneRank u b n x bins rows size) 0 (radix b.val)) :
    checkRows u b n x bins rows size = true := by
  apply List.all_eq_true.mpr
  intro i _
  simpa [oneRank,i.isLt] using h i.val (Nat.zero_le _) i.isLt

