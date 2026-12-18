import Uniform2754ChainRepairMax
import Uniform2754ChainRepairCanonical
import Uniform2754ChainRepairShapes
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

namespace Plan
variable {q z j m : ℕ} {p : ℚ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)
def timed (q z : ℕ) (s : Finset Spot) (x : Ticket) (b : Bucket n) (c : Line n k j B) :=
  d.permit s x b ∧ 0 ≤ c.2.2 ∧ viable q z B k x b c.1 ∧
    c.2.2=shares q z B k x b c.1 ∧
    ∃ (l : B ≤ 44) (sub : s⊆slotsHere d.w.width d.w.depth) (a : ↥s ↪ Fin n)
       (T : Finset (Fin n)) (_ : pinned36 k x b T)
       (u : Fin n → Role) (h : d.paid B x b (used B k x b T c.1) u a),
      c.2.1=d.makePaid l sub h ∧ ∀ j∈c.2.1.S,Timing.chosen k B x b c.1 j (c.2.1.v j)

theorem timed.asIssued {q z : ℕ} {x : Ticket} {b : Bucket n} {c : Line n k j B}
    (h : d.timed q z s x b c) : d.issued q z s x b c := by
  obtain ⟨u,t,v,m,l,sub,a,T,et,w,p,eq,_⟩ := h
  exact ⟨u,t,v,m,l,sub,a,T,Or.inr et,w,p,eq⟩

def lineID (c : Line n k j B) := (c.1,c.2.1)

theorem printTimed (l : B=28 ∨ B=32) (sub : s⊆slotsHere d.w.width d.w.depth)
    (hq : n ≤ q) (v : Wave.valid q z) (x : Ticket) (b : Bucket n) :
    ∃ A : Finset (Line n k j B), (∀ c ∈ A, d.timed q z s x b c) ∧
      Set.InjOn lineID (A : Set (Line n k j B)) ∧
      Masks.ind (d.permit s x b) ≤ ∑ c ∈ A,c.2.2 := by
  let _ : DecidableEq (Line n k j B) := Classical.typeDecidableEq _
  by_cases h : d.permit s x b
  · obtain ⟨a,T,et,L,valid,tot⟩ := d.timedExtraction l h hq v
    have get (ys : ↥L) : ∃ u, d.paid B x b (used B k x b T ys.val) u a ∧
        ∀ i∈used B k x b T ys.val,Timing.chosen k B x b ys.val i (u i) :=
      (valid ys.val ys.property).1.2
    choose u hu hw using get
    let out : ↥L → Line n k j B := fun ys =>
      (ys.val,d.makePaid (by omega) sub (hu ys),shares q z B k x b ys.val)
    have inj : Function.Injective out := fun _ _ e => Subtype.ext (congrArg Prod.fst e)
    refine ⟨L.attach.image out,?_,?_,?_⟩
    · intro c hc
      obtain ⟨o,_,rfl⟩ := mem_image.mp hc
      refine ⟨h,(valid _ o.property).2,(valid _ o.property).1.1,rfl,
        by omega,sub,a,T,et,u o,hu o,rfl,?_⟩
      intro i hi
      change i∈used B k x b T o.val at hi
      simpa only [out,makePaid,if_pos hi] using hw o i hi
    · intro a ha b hb e
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact congrArg out (Subtype.ext (congrArg Prod.fst e))
    rw [Masks.ind,if_pos h,sum_image inj.injOn]
    rw [←sum_attach] at tot
    exact tot
  exact ⟨∅,by simp,by simp [Set.InjOn],by simp [Masks.ind,h]⟩

private theorem collectTimed {X Y Z : Type} [Fintype X] [Fintype Y] (A : X → Y → Finset Z) :
    ∃ W : Finset Z, (∀ c∈W,∃ x b,c ∈ A x b) ∧ ∀ x b,A x b ⊆ W := by
  let _ : DecidableEq Z := Classical.typeDecidableEq _
  refine ⟨univ.biUnion fun x => univ.biUnion (A x),?_,?_⟩
  · intro c hc
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hc
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hx
    exact ⟨x,b,hb⟩
  exact fun x b c h => mem_biUnion.mpr ⟨x,mem_univ _,mem_biUnion.mpr ⟨b,mem_univ _,h⟩⟩

theorem timedBook (l : B=28 ∨ B=32) (sub : s⊆slotsHere d.w.width d.w.depth)
    (hq : n ≤ q) (v : Wave.valid q z)
    (Z : Scale) (lo : 29 ≤ n) (hi : n ≤ 73)
    (path : Route n (j+1) m p) (start : j+1 ≤ m) (stop : m ≤ B) (cut : j+12≤B) :
    ∃ W : Finset (Line n k j B), (∀ c∈W,∃ x b,d.timed q z s x b c) ∧
      Set.InjOn lineID (W : Set (Line n k j B)) ∧
      avg (fun x => probability (d.permit s x)) ≤
        ∑ c∈W,c.2.2*c.2.1.amount d.frame d.w.width m p Z := by
  choose A ok ids pay using d.printTimed l sub hq v
  obtain ⟨W,hit,subA⟩ := collectTimed A
  have entry (c) (hc : c∈W) : ∃ x b,d.timed q z s x b c := by
    obtain ⟨x,b,hb⟩ := hit c hc
    exact ⟨x,b,ok x b c hb⟩
  have nn (c) (hc : c∈W) : 0 ≤ c.2.2 := by
    obtain ⟨_,_,u⟩ := entry c hc
    exact u.2.1
  obtain ⟨M,subM,uniq,fee⟩ := MaxFee.prune lineID (fun c => c.2.2) W
  refine ⟨M,(fun c h => entry c (subM h)),uniq,
    Chart.weightedTotal Z lo hi path start stop cut (by omega) M
    (fun c => c.2.1) (fun c => c.2.2) _ (fun c h => nn c (subM h)) ?_⟩
  intro x b
  refine le_trans (pay x b) (MaxFee.bill lineID (fun c => c.2.2) fee
    (subA x b) (ids x b) _ ?_ ?_)
  · intro c h
    exact mul_nonneg (nn c (subM h)) (by unfold Masks.ind;split <;> norm_num)
  intro c hc t _ he
  obtain ⟨u,_,_,_,l',sub',_,_,_,_,e,z,_⟩ := ok x b c hc
  have eq : t.2.1=c.2.1 := congrArg Prod.snd he
  rw [eq,z,Masks.ind,if_pos (d.emittedPaid l' sub' e u stop),mul_one]
#print axioms timedBook
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

