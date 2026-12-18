import Uniform2754ChainRepairRoster
import Uniform2754ChainRepairMatch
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

variable {A R K T U : Finset (Fin n)} {r : Fin n → Run}

theorem bothTraced (m : r∈traces A) : first r⊆A ∧ final r⊆A := by
  constructor
  · intro i g
    apply (traced (i:=i) m).2.mp
    intro e
    have k := firstTrue.mp g
    rw [e] at k
    contradiction
  intro i g
  apply (traced (i:=i) m).2.mp
  intro e
  have k := finalTrue.mp g
  rw [e] at k
  contradiction

def joinSet (U A R K L X : Finset (Fin n)) := K ∪ L ∪ X ∪ (U \ (A ∪ R))

theorem cohort (k : K⊆T) (f : T ∪ (A ∪ R)=U) :
    T = joinSet U A R K (T ∩ R) (T ∩ (A \ K)) := by
  rw [←f]
  ext i
  have t : i∈K → i∈T := fun a => k a
  simp only [joinSet,mem_union,mem_sdiff,mem_inter]
  tauto

theorem joinCard (a : A ∪ R ⊆ U) (d : Disjoint A R) (k : K ⊆ A)
    {L X : Finset (Fin n)} (l : L ⊆ R) (x : X ⊆ A \ K) :
    (joinSet U A R K L X).card-K.card =
      L.card+X.card+(U.card-A.card-R.card) := by
  have u : K ∪ L ∪ X ⊆ A ∪ R := by
    apply union_subset
    · exact union_subset_union k l
    exact fun i m => mem_union_left _ (mem_sdiff.mp (x m)).1
  have p : Disjoint (K ∪ L ∪ X) (U \ (A ∪ R)) := disjoint_sdiff.mono_left u
  have v : Disjoint (K ∪ L) X := by
    rw [disjoint_union_left]
    refine ⟨disjoint_sdiff.mono_right x,?_⟩
    exact d.symm.mono l (x.trans sdiff_subset)
  rw [joinSet,card_union_of_disjoint p,card_union_of_disjoint v,card_union_of_disjoint (d.mono k l),
    card_sdiff_of_subset a,card_union_of_disjoint d]
  omega

theorem reuseCover (K U A R : Finset (Fin n)) (D : Finset (Finset (Fin n)))
    (h : ∀ T∈D, K⊆T ∧ T ∪ (A ∪ R)=U) :
    D ⊆ (R.powerset ×ˢ (A \ K).powerset).image (fun z => joinSet U A R K z.1 z.2) := by
  intro T t
  exact mem_image.mpr ⟨(T ∩ R,T ∩ (A \ K)),mem_product.mpr
    ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩,
    (cohort (h T t).1 (h T t).2).symm⟩
#print axioms joinCard
#print axioms reuseCover
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

