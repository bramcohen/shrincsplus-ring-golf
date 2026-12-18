import Uniform2754ChainRepairTerminal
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
abbrev Line (n : ℕ) (k : Fin 3) (j B : ℕ) :=
  OrderedOffers n × Chart n k (j+1) (j+12) B × ℚ

def issued (q z : ℕ) (s : Finset Spot) (x : Ticket) (b : Bucket n) (c : Line n k j B) :=
  d.permit s x b ∧ 0 ≤ c.2.2 ∧ viable q z B k x b c.1 ∧
    c.2.2=shares q z B k x b c.1 ∧
    ∃ (l : B ≤ 44) (sub : s⊆slotsHere d.w.width d.w.depth) (a : ↥s ↪ Fin n)
       (T : Finset (Fin n)) (_ : essential 36 k x b T ∨ pinned36 k x b T)
       (u : Fin n → Role) (h : d.paid B x b (used B k x b T c.1) u a),
      c.2.1=d.makePaid l sub h

theorem printPaid (l : B=28 ∨ B=32) (sub : s⊆slotsHere d.w.width d.w.depth)
    (hq : n ≤ q) (v : Wave.valid q z) (x : Ticket) (b : Bucket n) :
    ∃ A : Finset (Line n k j B), (∀ c ∈ A, d.issued q z s x b c) ∧
      Masks.ind (d.permit s x b) ≤ ∑ c ∈ A,c.2.2 := by
  let _ : DecidableEq (Line n k j B) := Classical.typeDecidableEq _
  by_cases h : d.permit s x b
  · obtain ⟨a,T,et,L,valid,tot⟩ := d.extractPaid l h hq v
    have get (ys : ↥L) : ∃ u, d.paid B x b (used B k x b T ys.val) u a :=
      (valid ys.val ys.property).1.2
    choose u hu using get
    let out : ↥L → Line n k j B := fun ys =>
      (ys.val,d.makePaid (by omega) sub (hu ys),shares q z B k x b ys.val)
    have inj : Function.Injective out := fun _ _ e => Subtype.ext (congrArg Prod.fst e)
    refine ⟨L.attach.image out,?_,?_⟩
    · intro c hc
      obtain ⟨o,_,rfl⟩ := mem_image.mp hc
      exact ⟨h,(valid _ o.property).2,(valid _ o.property).1.1,rfl,
        by omega,sub,a,T,Or.inl et,u o,hu o,rfl⟩
    rw [Masks.ind,if_pos h,sum_image inj.injOn]
    rw [←sum_attach] at tot
    exact tot
  exact ⟨∅,by simp,by simp [Masks.ind,h]⟩

private theorem collectAll {X Y Z : Type} [Fintype X] [Fintype Y] (A : X → Y → Finset Z) :
    ∃ W : Finset Z, (∀ c∈W,∃ x b,c ∈ A x b) ∧ ∀ x b,A x b ⊆ W := by
  let _ : DecidableEq Z := Classical.typeDecidableEq _
  refine ⟨univ.biUnion fun x => univ.biUnion (A x),?_,?_⟩
  · intro c hc
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hc
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hx
    exact ⟨x,b,hb⟩
  exact fun x b c h => mem_biUnion.mpr ⟨x,mem_univ _,mem_biUnion.mpr ⟨b,mem_univ _,h⟩⟩

theorem finiteBook (l : B=28 ∨ B=32) (sub : s⊆slotsHere d.w.width d.w.depth)
    (hq : n ≤ q) (v : Wave.valid q z)
    (Z : Scale) (lo : 29 ≤ n) (hi : n ≤ 73)
    (path : Route n (j+1) m p) (start : j+1 ≤ m) (stop : m ≤ B) (cut : j+12≤B) :
    ∃ W : Finset (Line n k j B), (∀ c∈W,∃ x b,d.issued q z s x b c) ∧
      avg (fun x => probability (d.permit s x)) ≤
        ∑ c∈W,c.2.2*c.2.1.amount d.frame d.w.width m p Z := by
  choose A ok pay using d.printPaid l sub hq v
  obtain ⟨W,hit,subA⟩ := collectAll A
  have entry (c) (hc : c∈W) : ∃ x b,d.issued q z s x b c := by
    obtain ⟨x,b,hb⟩ := hit c hc
    exact ⟨x,b,ok x b c hb⟩
  have nn (c) (hc : c∈W) : 0 ≤ c.2.2 := by
    obtain ⟨_,_,u⟩ := entry c hc
    exact u.2.1
  refine ⟨W,entry,Chart.weightedTotal Z lo hi path start stop cut (by omega) W
    (fun c => c.2.1) (fun c => c.2.2) _ nn ?_⟩
  intro x b
  have subW := subA x b
  refine le_trans (pay x b) (le_trans ?_ (sum_le_sum_of_subset_of_nonneg subW ?_))
  · apply sum_le_sum
    intro c hc
    obtain ⟨u,_,_,_,l',sub',_,_,_,_,e,z⟩ := ok x b c hc
    rw [z,Masks.ind,if_pos (d.emittedPaid l' sub' e u stop),mul_one]
  intro c hc _
  exact mul_nonneg (nn c hc) (by unfold Masks.ind;split <;> norm_num)
#print axioms finiteBook
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

