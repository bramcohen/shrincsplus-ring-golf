import Uniform2754OrdinaryHistoryProbeOwnerFiber
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
namespace Seam.Assignment
variable {N : Type} [DecidableEq N] {S T : Finset N}

theorem subPairs (h : Disjoint S T) (f : Finset N → ℚ) :
    (∑ x ∈ (S ∪ T).powerset,f x) =
      ∑ x ∈ S.powerset,∑ y ∈ T.powerset,f (x ∪ y) := by
  have res : (∑ z ∈ S.powerset ×ˢ T.powerset,f (z.1 ∪ z.2)) =
      ∑ x ∈ S.powerset,∑ y ∈ T.powerset,f (x ∪ y) := sum_product _ _ _
  rw [←res]
  symm
  refine sum_bij' (fun z _ => z.1 ∪ z.2) (fun x _ => (x ∩ S,x ∩ T)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨x,y⟩ := mem_product.mp hz
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp x) (mem_powerset.mp y))
  · intro x _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · intro z hz
    obtain ⟨x,y⟩ := mem_product.mp hz
    have a := mem_powerset.mp x
    have b := mem_powerset.mp y
    apply Prod.ext
    · ext i
      exact ⟨fun u => (mem_union.mp (mem_inter.mp u).1).resolve_right
        (fun v => disjoint_left.mp h (mem_inter.mp u).2 (b v)),
        fun u => mem_inter.mpr ⟨mem_union_left _ u,a u⟩⟩
    ext i
    exact ⟨fun u => (mem_union.mp (mem_inter.mp u).1).resolve_left
      (fun v => disjoint_left.mp h (a v) (mem_inter.mp u).2),
      fun u => mem_inter.mpr ⟨mem_union_right _ u,b u⟩⟩
  intro x hx
  rw [←inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp hx)]

abbrev Eval := ℕ → ℕ → ℚ
def payout (S : Finset N) (w : N → ℚ) (z : N → ℕ) (f : Eval) :=
  ∑ x ∈ S.powerset,(∏ i ∈ x,w i) * f x.card (∑ i ∈ x,z i)

theorem payoutJoin (h : Disjoint S T) (w : N → ℚ) (z : N → ℕ) (f : Eval) :
    payout (S ∪ T) w z f =
      payout S w z (fun i j => payout T w z (fun k l => f (i+k) (j+l))) := by
  unfold payout
  rw [subPairs h]
  apply sum_congr rfl
  intro x hx
  rw [mul_sum]
  apply sum_congr rfl
  intro y hy
  have e := h.mono (mem_powerset.mp hx) (mem_powerset.mp hy)
  rw [card_union_of_disjoint e,prod_union e,sum_union e,mul_assoc]

end Seam.Assignment
end

namespace Seam.Assignment
variable {N : Type} [DecidableEq N] {S T : Finset N}

def category (n : ℕ) (u : ℚ) (l : ℕ) (f : Eval) :=
  ∑ i ∈ range (n+1), (n.choose i:ℚ) * (u^i * f i (i*l))

theorem oneCategory {w : N → ℚ} {z : N → ℕ} {u : ℚ} {l : ℕ}
    (a : ∀ i ∈ S,w i=u) (b : ∀ i ∈ S,z i=l) (f : Eval) :
    payout S w z f = category S.card u l f := by
  have mem : ∀ x ∈ S.powerset,x.card ∈ range (S.card+1) :=
    fun x hx => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hx)))
  rw [payout,category,←sum_fiberwise_of_maps_to mem]
  apply sum_congr rfl
  intro i _
  have e : S.powerset.filter (fun x => x.card=i)=powersetCard i S := by
    ext x
    rw [mem_filter,mem_powersetCard,mem_powerset]
  rw [e]
  calc
    _ = ∑ _ ∈ powersetCard i S,u^i * f i (i*l) := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨sub,s⟩ := mem_powersetCard.mp hx
      rw [prod_congr rfl (fun j h => a j (sub h)),sum_congr rfl (fun j h => b j (sub h)),
        prod_const,sum_const,smul_eq_mul,s]
    _ = _ := by rw [sum_const,card_powersetCard,nsmul_eq_mul]

structure Block where
  n : ℕ
  u : ℚ
  recent : ℕ

def aggregate : List Block → Eval → ℚ
  | [],f => f 0 0
  | c::cs,f => category c.n c.u c.recent (fun i j =>
      aggregate cs (fun k l => f (i+k) (j+l)))

inductive Partition (w : N → ℚ) (z : N → ℕ) : Finset N → List Block → Prop
  | empty : Partition w z ∅ []
  | step {X Y : Finset N} {u : ℚ} {l : ℕ} {cs : List Block}
      (h : Disjoint X Y) (a : ∀ i ∈ X,w i=u) (b : ∀ i ∈ X,z i=l)
      (tail : Partition w z Y cs) : Partition w z (X ∪ Y) (⟨X.card,u,l⟩::cs)

theorem tally {w : N → ℚ} {z : N → ℕ} {cs : List Block} (h : Partition w z S cs)
    (f : Eval) : payout S w z f = aggregate cs f := by
  induction h generalizing f with
  | empty => simp [payout,aggregate]
  | step d a b _ ih =>
    rw [payoutJoin d,oneCategory a b,aggregate]
    simp_rw [ih]

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.Overlap
variable {D E F N W : Type} [Fintype D] [Fintype E] [Fintype F] [Fintype N] [Fintype W]
  [DecidableEq D] [DecidableEq E] [DecidableEq F] [DecidableEq N] [DecidableEq W]
  {U : Finset D} {B : Finset E} {r : ℕ}


omit [DecidableEq D] [DecidableEq F] in
theorem joint (U : Finset D) (E F W : Type) [Fintype E] [Fintype F] [Fintype W]
    [DecidableEq E] [DecidableEq W] (r : ℕ) {w : N → ℚ} {z : N → ℕ}
    {cs : List Block} (h : Partition w z univ cs) (bill : ℕ → ℚ) :
    let m := Fintype.card D + (Fintype.card E - r)
    (∑ x ∈ rows U E F N W r,(∏ i ∈ support x,w i)*bill (∑ i ∈ support x,z i)) =
      ((U.card.choose r * (Fintype.card E).descFactorial r *
        m.factorial * (Fintype.card W).descFactorial (Fintype.card F) : ℕ) : ℚ) *
        aggregate cs (fun n k => if n=m then bill k else 0) := by
  intro m
  rw [weighted U E F W r (fun V : Finset N => (∏ i ∈ V,w i)*bill (∑ i ∈ V,z i)),
    ←tally h,payout]
  have e : powersetCard m (univ : Finset N) = univ.powerset.filter (fun x => x.card=m) := by
    ext x
    rw [mem_filter,mem_powerset,mem_powersetCard]
  rw [e,sum_filter]
  simp only [mul_ite,mul_zero,m]

end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
