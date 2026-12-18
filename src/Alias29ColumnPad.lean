import Alias29ColumnLink
namespace Alias29.Shortage
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.External.Experiment
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option exponentiation.threshold 10000
structure Padding (T : Type) (L : List T) where
  pick : Sites ↪ T
  index : T → Sites
  back : ∀ x ∈ L, pick (index x) = x

def pad {T : Type} [Fintype T] [DecidableEq T] (L : List T)
    (h : L.length ≤ 21549) (e : 21549 ≤ Fintype.card T) : Padding T L := by
  let r := exists_subsuperset_card_eq (subset_univ L.toFinset) ((List.toFinset_card_le L).trans h)
    (show 21549 ≤ #(univ : Finset T) from e)
  let t := r.choose
  have ct : #t = 21549 := r.choose_spec.2.2
  let eq : t ≃ Sites := Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans ct)
  refine ⟨eq.symm.toEmbedding.trans (Function.Embedding.subtype _),
    fun x => if hx : x ∈ t then eq ⟨x,hx⟩ else 0,?_⟩
  intro x hx
  have hxt : x ∈ t := r.choose_spec.1 (List.mem_toFinset.mpr hx)
  rw [dif_pos hxt]
  exact congrArg Subtype.val (eq.symm_apply_apply ⟨x,hxt⟩)

def Spacious (s : Shp) := 2 * s.cap ≤ 21549 ∧ 21549 ≤ Fintype.card (Inp Node s)
theorem spacious3 (b n : Nat) (l r : Shp) (e : tr 3 = join b n l r) : Spacious l := by
  have z : (match tr 3 with
    | tip _ => false
    | join _ _ a _ => decide (2 * a.cap ≤ 21549) && (match a with | tip _ => false | join _ _ _ _ => true)) = true := by
      decide +kernel
  rw [e] at z
  cases l with
  | tip _ => simp at z
  | join _ _ _ _ =>
    simp only [Bool.and_true,decide_eq_true_eq] at z
    refine ⟨z,?_⟩
    change 21549 ≤ Fintype.card (BitVec 129 × BitVec 129)
    rw [Fintype.card_prod,Fintype.card_congr BitVec.equivFin.toEquiv,Fintype.card_fin]
    decide +kernel

def slots {l : Shp} (h : Spacious l) (o : Orc Node Ans l) :=
  pad (exl merkleNodeOf rsd l o) ((exl_length merkleNodeOf rsd l o).trans h.1) h.2

#print axioms spacious3
#print axioms slots
end
end Alias29.Shortage
