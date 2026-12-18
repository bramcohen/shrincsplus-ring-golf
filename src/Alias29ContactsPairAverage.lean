import Alias29ContactsPairTicket
import Alias29ContactsPairRanks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Paths PhysicalRanks Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1150000
set_option maxRecDepth 11000

theorem swapAvg {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℚ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  unfold avg
  rw [←sum_div,←sum_div,sum_comm]
  ring

variable (k : Fin 3) {n : ℕ} (seen : Bool)
def sampleMean (z : Core k) (a : Bucket n) :=
  avg (fun v => avg (fun c => avg (fun d =>
    Masks.ind (branch seen k n a ((draw k).symm (z,v,c,d))))))

theorem samplePrice (z : Core k) (a : Bucket n) :
    sampleMean k seen z a ≤
      avg (fun v => if Need (routeOf k z) (HPath k a) ((drawAll k (Fin n) a).2.1,v) 0 false seen
        then observed k a (coreWord k z) else 0) := by
  have : Nonempty (Event.Other k) := ⟨⟨0,by positivity⟩⟩
  apply avgMono
  intro v
  rw [guardObserved]
  let E := Need (routeOf k z) (HPath k a) ((drawAll k (Fin n) a).2.1,v) 0 false seen
  have q (c : Column) (d : Event.Other k) :
      Masks.ind (branch seen k n a ((draw k).symm (z,v,c,d))) ≤
        Masks.ind (E ∧ Guard (Event.terminal k ∘ a) (realize ((routeOf k z).site 44) c)) := by
    unfold Masks.ind
    split
    · rename_i e
      have t := branchImplies k a _ e
      rw [←sameEnd k ((draw k).symm (z,v,c,d))] at t
      simp only [trials,target,Equiv.apply_symm_apply] at t
      rw [if_pos t]
    split <;> norm_num
  have u := avgMono (fun c => avgMono (q c))
  simp only [avgConst] at u
  change _ ≤ if E then _ else _
  by_cases e : E
  · simpa only [e,if_true,true_and] using u
  simpa only [if_neg e,e,false_and,Masks.ind,if_false,avgConst] using u

theorem fixedPrice (z : Core k) (n : ℕ) :
    avg (sampleMean k (n:=n) seen z) ≤ avg (fun a : Fin n → Core k =>
       price (routeOf k z) 11 false seen (routeOf k ∘ a)) := by
  have : Nonempty (Fin n → Event.Other k) := ⟨fun _ => ⟨0,by positivity⟩⟩
  refine (avgMono (samplePrice k (n:=n) seen z)).trans ?_
  rw [decompose k (Fin n)]
  apply avgMono
  intro a
  refine le_trans ?_ (ranksBound (routeOf k z) (routeOf k ∘ a) 11 (by decide) false seen)
  rw [avgProd]
  apply avgMono
  intro y
  simp only [HPath,observed,guardData,Equiv.apply_symm_apply,avgConst]
  rw [swapAvg (A:=Fin n → Column) (B:=Vector11)]
  apply avgMono
  intro v
  rw [realized]
  split_ifs
  · simp only [momentAt,pow_one]
    exact le_rfl
  simp [avg]

#print axioms samplePrice
#print axioms fixedPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
