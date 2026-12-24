import Uniform2753Reduced
import Uniform2753Ranks
import Uniform2753Rows
namespace Uniform2753.Bridge
open Finset Alt131 ShrincsGolfCandidate.Match Uniform2753.Residues
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def exponent : Fin 3 → ℕ := ![41,46,52]
def localRate (l : ℕ) (i : Fin 3) : Fin 8 → ℝ :=
  if i.val = 0 then ![Failed l 124 10611 898520 (by decide), Failed l 512 2430 10611 (by decide), Failed l 256 861 2430 (by decide), Failed l 128 385 861 (by decide), Failed l 64 198 385 (by decide), Failed l 32 112 198 (by decide), Failed l 16 72 112 (by decide), Failed l 16 64 72 (by decide)] else
  if i.val = 1 then ![Failed l 78 9270 1090041 (by decide), Failed l 512 2283 9270 (by decide), Failed l 256 841 2283 (by decide), Failed l 128 385 841 (by decide), Failed l 54 185 385 (by decide), Failed l 32 112 185 (by decide), Failed l 16 75 112 (by decide), Failed l 16 68 75 (by decide)] else
  ![Failed l 90 10988 1328199 (by decide), Failed l 512 2482 10988 (by decide), Failed l 256 878 2482 (by decide), Failed l 128 395 878 (by decide), Failed l 60 199 395 (by decide), Failed l 32 118 199 (by decide), Failed l 16 79 118 (by decide), Failed l 8 61 79 (by decide)]

theorem localBound (l : ℕ) (hl : l = 119 ∨ l = 120) (i : Fin 3) (d : Fin 8) :
    localRate l i d ≤ 4093 / 2^(exponent i+12) := by
  fin_cases i <;> fin_cases d
  · exact reduced_pair0_0_41 l hl
  · exact reduced_pair0_1_41 l hl
  · exact reduced_pair0_2_41 l hl
  · exact reduced_pair0_3_41 l hl
  · exact reduced_pair0_4_41 l hl
  · exact reduced_pair0_5_41 l hl
  · exact reduced_pair0_6_41 l hl
  · exact reduced_pair0_7_41 l hl
  · exact reduced_pair1_0_46 l hl
  · exact reduced_pair1_1_46 l hl
  · exact reduced_pair1_2_46 l hl
  · exact reduced_pair1_3_46 l hl
  · exact reduced_pair1_4_46 l hl
  · exact reduced_pair1_5_46 l hl
  · exact reduced_pair1_6_46 l hl
  · exact reduced_pair1_7_46 l hl
  · exact reduced_pair2_0_52 l hl
  · exact reduced_pair2_1_52 l hl
  · exact reduced_pair2_2_52 l hl
  · exact reduced_pair2_3_52 l hl
  · exact reduced_pair2_4_52 l hl
  · exact reduced_pair2_5_52 l hl
  · exact reduced_pair2_6_52 l hl
  · exact reduced_pair2_7_52 l hl

variable {Ω ι : Type} [Fintype Ω]
structure Lists (i : Fin 3) (Ω ι : Type) [Fintype Ω] where
  width : Fin 255 → ℕ
  widths : ∀ a, width a = 119 ∨ width a = 120
  depth : Fin 255 → Fin 8
  short : Fin 255 → Ω → Prop
  charge : ∀ a, pr (short a) ≤ localRate (width a) i (depth a)
  clash : Ω → Prop
  collision : pr clash ≤ 1/2^86
  list : Ω → List ι
  full : ∀ o, ¬clash o → (∀ a, ¬short a o) →
    (list o).Nodup ∧ (list o).length = offers (i.val+1)

variable {i : Fin 3}
def Lists.bad (s : Lists i Ω ι) (o : Ω) := (∃ a ∈ univ, s.short a o) ∨ s.clash o

theorem Lists.bill (s : Lists i Ω ι) : pr s.bad ≤ (loss (i.val+1):ℝ) := by
  have u := pr_exists univ s.short (4093 / 2^(exponent i+12))
    (fun a _ => (s.charge a).trans (localBound _ (s.widths a) i _))
  refine (pr_or _ _).trans ((add_le_add u s.collision).trans ?_)
  rw [card_univ,Fintype.card_fin]
  fin_cases i <;> norm_num [exponent,loss,ER]

def Lists.toSearch (s : Lists i Ω ι) (r : Ranks (i.val+1)) : Search (i.val+1) Ω ι where
  r := r
  unavailable := s.bad
  list := s.list
  shortage := s.bill
  distinct o h := (s.full o (fun c => h (.inr c))
    (fun a u => h (.inl ⟨a,mem_univ _,u⟩))).1
  length o h := (s.full o (fun c => h (.inr c))
    (fun a u => h (.inl ⟨a,mem_univ _,u⟩))).2

theorem ownerBudget (u : ℕ) (hu : u = 16 ∨ u = 32 ∨ u = 64) :
    Uniform2754.Shortage.bill u + 1/2^80 ≤ (loss 0:ℝ) := by
  exact (add_le_add_left (Uniform2754.Offer.uniform u hu) _).trans (by norm_num [loss])

theorem boundForRanks [Nonempty Ω] [Fintype ι] [DecidableEq ι] (s : Lists i Ω ι)
    (e : Uniform2753.Fold.Row.Ranking i.succ) (t : ℕ) (ht : t < newCT (i.val+1)) :
    pr (s.toSearch (Uniform2753.Fold.Row.makeRanks i.succ e t ht)).failed ≤
      (pL (i.val+1):ℝ) := Search.bound _ i.succ.isLt
#print axioms boundForRanks
#print axioms ownerBudget
end
end Uniform2753.Bridge
