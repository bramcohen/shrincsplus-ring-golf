import Uniform2754OrdinaryHistoryProbeOwnerGroups
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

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

#print axioms tally
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
