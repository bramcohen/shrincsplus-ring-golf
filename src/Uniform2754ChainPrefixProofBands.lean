import Uniform2754ChainPrefixProofFineGrid
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Coarse
variable {b u : ℕ} {g : Fin n → Status} {w : Window}

def each (t : ℕ) : Half := ((t:ℚ)/2048,(t:ℚ)/2048)
def hot (b : ℕ) (g : Fin n → Status) (a : ℕ) :=
  (atAge b g a).filter (fun i => badge (g i) ≠ 1)

def recent (b : ℕ) (g : Fin n → Status) :=
  (atAge b g 1 ∪ atAge b g 2) ∪ atAge b g 3

theorem hotSize (p : Unique b g) (a : ℕ) (l : a<4) : (hot b g a).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have u : ageAt b (g i) = a := (mem_filter.mp (mem_filter.mp hi).1).2
  have v : ageAt b (g j) = a := (mem_filter.mp (mem_filter.mp hj).1).2
  exact p.2 i j (u.trans_lt l) (u.trans v.symm) (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem historySize (h : Tracks b g w) : (recent b g).card ≤ w.x+w.y+w.z := by
  exact (card_union_le _ _).trans
    (add_le_add ((card_union_le _ _).trans (add_le_add h.x.le h.y.le)) h.z)

theorem uniform (hu : Width u) (hb : b<11) (p : Unique b g) (i : Fin n) :
    tickets g u b i ≤ each 4 ∧
      (i ∉ hot b g 2 ∪ hot b g 3 → tickets g u b i ≤ each 1) := by
  have c := maxRate hu hb p.1 i false
  have d := maxRate hu hb p.1 i true
  have v := mem_range.mp (ageBound i g b)
  have tag := (legalAge (p.1.1 i)).2
  have l := flatTop hu hb
  simp only [hot,atAge,mem_union,mem_filter,mem_univ,true_and,tickets,price,each,Prod.mk_le_mk]
  generalize ageAt b (g i)=r at *
  generalize badge (g i)=s at *
  interval_cases r <;> rcases tag with rfl|rfl|rfl <;>
    norm_num [Paired.gate,enter] at c d ⊢ <;> (repeat' apply And.intro) <;> linarith

theorem fill (h : Tracks b g w) (r : ℕ) (lo : w.x+w.y+w.z ≤ r) (hi : r ≤ n-w.k) :
    ∃ S : Finset (Fin n), recent b g ⊆ S ∧ S ⊆ univ \ atAge b g 0 ∧
      S.card = r ∧ ∀ i ∈ (univ \ atAge b g 0) \ S, ageAt b (g i) = 4 := by
  have sub : recent b g ⊆ univ \ atAge b g 0 := by
    intro i
    simp [recent,atAge]; omega
  have sz : r ≤ (univ \ atAge b g 0).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,h.k];exact hi
  obtain ⟨S,a,c,e⟩ := exists_subsuperset_card_eq sub ((historySize h).trans lo) sz
  refine ⟨S,a,c,e,?_⟩
  intro i v
  have l := mem_range.mp (ageBound i g b)
  have z : i ∉ recent b g := fun q => (mem_sdiff.mp v).2 (a q)
  simp [recent,atAge] at z v
  omega

#print axioms uniform
#print axioms fill
end Mixed.Coarse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
