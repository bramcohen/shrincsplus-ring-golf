import Uniform2754OrdinaryHistoryProbeOwnerRelabel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

theorem axes {A : Type} {n : ℕ} (s : Fin (n+1) → Finset A)
    (f : (Fin (n+1) → A) → ℚ) :
    (∑ x ∈ Fintype.piFinset s,f x) =
      ∑ a ∈ s 0,∑ y ∈ Fintype.piFinset (fun i : Fin n => s i.succ),
        f (Fin.cons a y) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
  let m := s 0 ×ˢ Fintype.piFinset (fun i : Fin n => s i.succ)
  have valid (v : A × (Fin n → A)) : e v ∈ Fintype.piFinset s ↔ v ∈ m := by
    rw [Fintype.mem_piFinset,Fin.forall_fin_succ,mem_product,Fintype.mem_piFinset]
    simp only [e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
  have same : Fintype.piFinset s = m.map e.toEmbedding := by
    ext x
    rw [mem_map]
    exact ⟨fun h => ⟨e.symm x,(valid _).mp (by simpa using h),e.apply_symm_apply x⟩,
      by rintro ⟨v,h,rfl⟩;exact (valid v).mpr h⟩
  rw [same,sum_map,sum_product] <;> rfl

theorem noAxes {A : Type} (s : Fin 0 → Finset A) :
    Fintype.piFinset s = {fun i => Fin.elim0 i} := by
  ext x
  rw [Fintype.mem_piFinset,mem_singleton]
  exact ⟨fun _ => funext fun i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩

#print axioms axes
end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

abbrev Atom (I X : Type) := Σ _ : I,(X × PhysicalRanks.Column) × Vector11
def domain (a : BidRow I p w q) : Finset (Atom I X) :=
  a.choices.sigma fun i => (a.pool i ×ˢ univ) ×ˢ univ

def fee (v : Vector11 → ℚ) (a : BidRow I p w q) (z : Atom I X) :=
  a.pay z.1 * v z.2.2 / 1020
def read (z : Atom I X) : Blend.Draw X Vector11 := (z.2.1.1,z.2.1.2,z.2.2)

theorem drawCons (v : Vector11 → ℚ) (a : BidRow I p w q) (L : List (BidRow I p w q))
    (f : List (Blend.Draw X Vector11) → ℚ) :
    BidRow.draws v (a::L) f =
      ∑ z ∈ domain a,fee v a z * BidRow.draws v L (fun y => f (read z :: y)) := by
  rw [BidRow.draws,domain,sum_sigma]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_product]
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_div,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [read,fee]
  ring

theorem productDraw (v : Vector11 → ℚ) (a : Fin n → BidRow I p w q)
    (f : List (Blend.Draw X Vector11) → ℚ) :
    BidRow.draws v (List.ofFn a) f =
      ∑ z ∈ Fintype.piFinset (fun k => domain (a k)),
      (∏ k,fee v (a k) (z k)) * f (List.ofFn (fun i => read (z i))) := by
  induction n generalizing f with
  | zero => rw [noAxes,sum_singleton];simp [BidRow.draws]
  | succ n ih =>
    rw [List.ofFn_succ,drawCons,axes]
    apply sum_congr rfl
    intro x _
    rw [ih,mul_sum]
    apply sum_congr rfl
    intro y _
    simp only [Fin.prod_univ_succ,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc]

#print axioms productDraw
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
