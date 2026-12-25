import Uniform2752Residues
import Alias29PortSignerScan
namespace Uniform2752.Reuse
open ShrincsGolfCandidate.Match Uniform2752.Residues Finset
noncomputable section
set_option autoImplicit false
variable {n m : ℕ} {A : Type}
def pairs (label : A → Fin m) (a b : Fin n → A) :=
  prs (fun x y => decide (label x = label y))
    ((List.finRange n).map a) ((List.finRange n).map b)

theorem pairs_length (label : A → Fin m) (a b : Fin n → A) :
    (pairs label a b).length = cnt (label ∘ a) (label ∘ b) := by
  classical
  let L := List.finRange n
  let rel := fun i j => decide (label (a i) = label (b j))
  have map : pairs label a b = (prs rel L L).map (Prod.map a b) := by
    simp only [pairs, prs, List.flatMap_map, List.map_flatMap, List.filter_map, List.map_map]
    rfl
  have nd := prs_nodup rel L L (List.nodup_finRange n) (List.nodup_finRange n)
  rw [map,List.length_map,← List.toFinset_card_of_nodup nd]
  unfold cnt
  congr 1
  ext p
  simp [mem_prs,L,rel]

def pairScan (T : ℕ) (label : A → Fin m) (a b : Fin n → A) :=
  (pairs label a b).take T

theorem pairScan_ok (T : ℕ) (label : A → Fin m) (a b : Fin n → A)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (enough : T ≤ cnt (label ∘ a) (label ∘ b)) :
    (pairScan T label a b).Nodup ∧ (pairScan T label a b).length = T := by
  constructor
  · exact (prs_nodup _ _ _ ((List.nodup_finRange n).map ha)
      ((List.nodup_finRange n).map hb)).take
  · simp [pairScan,pairs_length,Nat.min_eq_left enough]
#print axioms pairScan_ok
end
end Uniform2752.Reuse
