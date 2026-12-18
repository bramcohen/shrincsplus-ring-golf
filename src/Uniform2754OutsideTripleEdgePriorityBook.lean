import Uniform2754OutsideTripleEdgePriorityBill
import Uniform2754OutsideTripleOwnerBook
import Uniform2754OutsideTripleInteriorCell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
open Contacts Batch Finset Uniform2754.HighSource Paths Tensor Repair Interior Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 23000
variable {n j : ℕ} {k : Fin 3} {r : Ticket}

structure Valid (k : Fin 3) (r : Ticket) (C : Finset (Sheet n j)) : Prop where
  all : ∀ a, deepAt j k n a r →
      ∃ s ∈ C, eligible s.D s.T k r a ∧ ∀ t∈s.T, repair t k n a r
  tight : ∀ s∈C,s.D.Tight j s.T

theorem priorityBook (k : Fin 3) (r : Ticket) (hj : j ≤ 27) :
    ∃ C : Finset (Sheet n j), Valid k r C := by
  let X := {a : Bucket n // deepAt j k n a r}
  have one (x : X) : ∃ s : Sheet n j,eligible s.D s.T k r x.val ∧
      (∀ t∈s.T, repair t k n x.val r) ∧ s.D.Tight j s.T := by
    obtain ⟨D,T,h,u,v,w,l⟩ := priorityCover hj x.property
    exact ⟨⟨D,T,h,u,w.coverSlot⟩,l,v,w⟩
  choose f ok using one
  refine ⟨univ.image f,?_,?_⟩
  · intro a ha
    exact ⟨f ⟨a,ha⟩,mem_image_of_mem f (mem_univ _),(ok ⟨a,ha⟩).1,(ok ⟨a,ha⟩).2.1⟩
  intro s hs
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  exact (ok x).2.2

theorem gather {C : Finset (Sheet n j)} (ok : Valid k r C)
    (P : Bucket n → Prop) (h : ∀ a, P a → deepAt j k n a r) :
    (∑ a, Masks.ind (P a)) ≤ ∑ s ∈ C,
      mass (priority s.D s.T k r) (fun a => P a ∧ ∀ t∈s.T, repair t k n a r) := by
  unfold mass
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  have nn (s : Sheet n j) (_ : s ∈ C) : 0 ≤ @ite ℚ (P a ∧ ∀ t∈s.T,repair t k n a r)
      (Classical.propDecidable _) (priority s.D s.T k r a) 0 := by split; exact indNN _; exact le_rfl
  by_cases p : P a
  · obtain ⟨s,hs,u,v⟩ := ok.all a (h a p)
    refine le_trans ?_ (single_le_sum nn hs)
    rw [if_pos ⟨p,v⟩,priority,Masks.ind,Masks.ind,if_pos p,if_pos u]
  rw [Masks.ind,if_neg p]
  exact sum_nonneg nn

theorem issue (s : Sheet n j) (tight : s.D.Tight j s.T) (hj : j≤27) (hn : n≤28) (v : Names n) :
    mass (priority s.D s.T k r) (fun a => pins j k a r v ∧ ∀ t∈s.T,repair t k n a r) ≤
      s.D.factor s.T * (net k r s.D s.T (pin k j r v) * ∑ a : Bucket n,taken k r a) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (netOrders tight hj k r v) (s.D.factorNN _))
  have ok (m) (hm : m ∈ three j v) : m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ ∀ t∈s.T,t < m.u := by
    obtain ⟨h,e⟩ := Interior.admissible v hj m hm
    rw [e]
    exact ⟨h.2.1,by have := h.1;omega,s.pre⟩
  have b := s.D.bound (prioritySupported s.D s.T k r) s.T s.sorted s.pre hj hn (three j v) ok
  refine le_trans ?_ (b.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (belowBooked v a)
      (prioritySupported s.D s.T k r |>.nn a)) (s.D.factorNN _)))
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i e
    rw [if_pos (And.intro e.1.1.1 e.2),weightedCost,fromPins hj e.1,mul_one]
  split
  · exact mul_nonneg (prioritySupported s.D s.T k r |>.nn a) (indNN _)
  exact le_rfl

def netQuote (k : Fin 3) (r : Ticket) (C : Finset (Sheet n j)) (v : Names n) :=
  ∑ s∈C,s.D.factor s.T * net k r s.D s.T (pin k j r v)

theorem pinQuote {C : Finset (Sheet n j)} (ok : Valid k r C)
    (hj : j ≤ 27) (hn : n ≤ 28) (v : Names n) :
    (∑ a,Masks.ind (pins j k a r v)) ≤ netQuote k r C v * ∑ a : Bucket n,taken k r a := by
  rw [netQuote,sum_mul]
  refine (gather ok _ (fun _ e => e.1.1)).trans (sum_le_sum fun s hs => ?_)
  rw [mul_assoc]
  exact issue s (ok.tight _ hs) hj hn v

theorem fixedPinCost {C : Ticket → Finset (Sheet n j)} (ok : ∀ r,Valid k r (C r))
    (hj : j ≤ 27) (hn : n ≤ 28) (v : Names n) :
    pinCost j k v ≤ interiorMean k n (fun r => netQuote k r (C r) v * ∑ a : Bucket n,taken k r a) := by
  have eq : pinCost j k v = interiorMean k n (fun r => ∑ a,Masks.ind (pins j k a r v)) := by
    simp only [pinCost,interiorMean,avg,←mul_sum,←sum_div]
    rw [sum_comm]
  rw [eq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (avgMono fun r => pinQuote (ok r) hj hn v) (Load.capPos _)) (Nat.cast_nonneg _)

private theorem joint {α β : Type} [Fintype α] (f : α → Finset β) :
    ∃ C : Finset β,∀ s,s∈C ↔ ∃ x,s∈f x := by
  letI : DecidableEq β := fun a b => Classical.propDecidable (a=b)
  refine ⟨univ.biUnion f,?_⟩
  simp

theorem commonBook (k : Fin 3) (hj : j ≤ 27) :
    ∃ C : Finset (Sheet n j), ∀ r, Valid k r C := by
  choose f ok using fun r => priorityBook (n:=n) k r hj
  obtain ⟨C,hC⟩ := joint f
  refine ⟨C,fun r => ⟨?_,?_⟩⟩
  · intro a ha
    obtain ⟨s,hs,h,e⟩ := (ok r).all _ ha
    exact ⟨s,(hC s).mpr ⟨r,hs⟩,h,e⟩
  intro s hs
  obtain ⟨x,h⟩ := (hC s).mp hs
  exact (ok x).tight _ h

#print axioms commonBook
#print axioms priorityBook
#print axioms fixedPinCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
