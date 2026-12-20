import Uniform2754HighSourceOrderedEventOrdMultiCompare
import Uniform2754HighSourceOrderedEventOrdMultiPayout
import Uniform2754HighSourceOrderedEventOrdMarkerGroup

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

def evaluated (f : Value) (x : Res) (n : ℕ) (l : List Outcome) :=
  f (collected x l) (n + companions l)

theorem evaluated_cons (f : Value) (x : Res) (n : ℕ) (o : Outcome) :
    (fun l => evaluated f x n (o::l)) = evaluated f (x ⊔ o.1) (n+o.2.toNat) := by
  funext l
  have hm : collected x (o::l) = collected (x ⊔ o.1) l := by
    funext d
    simp only [collected,List.any_cons,Pi.sup_apply]
    cases x d <;> cases o.1 d <;> rfl
  simp only [evaluated,hm,companions,List.map_cons,List.sum_cons,Nat.add_assoc]

def priced (k : Fin 3) (r : Ticket) (a : ℕ) (i : Helper) (R : Schedule) :=
  ∀ (f : Value), Marker.Good f → ∀ x n,
    realValue k r a i (fun o => f (x ⊔ o.1) (n+o.2.toNat)) ≤
      probability i.keep * roll R f [0,1,2,3] .active x n

theorem many_markers (k : Fin 3) (r : Ticket) (a : ℕ) {xs : List Helper} {rs : List Schedule}
    (h : List.Forall₂ (priced k r a) xs rs) {f : Value} (hf : Marker.Good f) (x : Res) (n : ℕ) :
    actualFold k r a xs (evaluated f x n) ≤
      (xs.map (fun j => probability j.keep)).prod * groupPrice f rs x n := by
  induction h generalizing x n with
  | nil =>
    have he : collected x [] = x := by funext i; simp [collected]
    simp [actualFold,groupPrice,evaluated,he,companions]
  | @cons i R xs rs hi _ ih =>
    let C := (xs.map (fun j => probability j.keep)).prod
    have hn : 0 ≤ C := by
      apply List.prod_nonneg
      intro v hv
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      exact probNN _
    let G : Pay := fun o => groupPrice f rs (x ⊔ o.1) (n+o.2.toNat)
    rw [actualFold,groupPrice,List.map_cons,List.prod_cons]
    apply (real_scale k r a i _ G C (fun o => by rw [evaluated_cons]; exact ih _ _)).trans
    apply (mul_le_mul_of_nonneg_left (hi _ (group_good hf rs) x n) hn).trans
    unfold C
    exact le_of_eq (by ring)

#print axioms many_markers
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
