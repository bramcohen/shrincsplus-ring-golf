import Uniform2754OrdinaryHistoryProbePickAny
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {start : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment PhysicalSum
namespace BatchData
variable (a : BatchData p w start b) (d : Fin 4) (q0 : Vector11)
  {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
  (early late : Chart)

open Signed Reentry.Uniform2754.HighSource.Rolling
def base := ∏ k,a.N (a.labels k)
theorem invoiceFactor : (∏ i,(a.centers i).M) * a.base = ∏ j,a.N j := by
  rw [←Equiv.prod_comp a.indexing a.N,Fintype.prod_sum_type]
  rfl

theorem rankTotal (q0 : Vector11) : ∑ j,uniformRank j=1 := by
  have nz : 0 < Fintype.card Vector11 := Fintype.card_pos_iff.mpr ⟨q0⟩
  simp only [uniformRank,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (by positivity)]

theorem groupedCost (size : Fintype.card H ≤ 78)
    (order : Named D early.D late.D start b → Equiv.Perm (Fin (Fintype.card a.Away)))
    (g : (D ⊕ early.D) → Cost) (L : List (D ⊕ early.D)) (h : L.Nodup) (all : L.toFinset=univ)
    {m : (↥(Assignment.common start b)) → ℚ} {z : (↥(Assignment.common start b)) → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (R : Finset late.D → ℕ → ℕ → List (ℚ × ℚ))
    (proof : ∀ B : Finset late.D,∀ r ∈ range (Fintype.card (D ⊕ early.D)+1),
      ∀ x ∈ Assignment.rows (univ : Finset (D ⊕ early.D)) (↥(Bᶜ)) (↥B) (↥(Assignment.common start b)) (↥(Assignment.extra start b)) r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers (wholeList (a.batchRow d q0 root score early late (Assignment.pack B x) (order (Assignment.pack B x)))) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ R B r (∑ j ∈ support x,z j)) ∧
      (K.map Prod.fst).prod = a.base*((∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L)) :
    (∑ x : Named D early.D late.D start b,packet start b early late (restored d a.Z a.indexing a.centers q0 root score) x) ≤
    ∑ B : Finset late.D,∑ r ∈ range (Fintype.card (D ⊕ early.D)+1),
    (∏ i,a.N i) * mix (L.map g)
      (Assignment.bill (Fintype.card (D ⊕ early.D)) (Fintype.card late.D - B.card) B.card (Fintype.card (↥(Assignment.extra start b)))
        r cs (fun i k => mix (R B r k) (rateTable (Fintype.card a.Live)) i)) 0 := by
  have cnt : Fintype.card a.Live + Fintype.card a.Away ≤ 78 := by
    rw [←Fintype.card_congr a.indexing,Fintype.card_sum,Fintype.card_fin] at size
    exact size
  let rows := fun y => a.batchRow d q0 root score early late y (order y)
  have hprice := fullAny uniformRank (rankTotal q0) (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
    (fun _ _ => rfl) (fun _ _ => rfl) a.centers rows cnt a.base g L h all part R proof
  simp_rw [a.invoiceFactor] at hprice
  exact (sum_le_sum fun y _ => a.realized d q0 root score early late y (order y)).trans hprice

#print axioms groupedCost
end BatchData
end

variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {start : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment PhysicalSum
namespace BatchData
variable (a : BatchData p w start b) (d : Fin 4) (q0 : Vector11)
  {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
  (early late : Chart)

open Signed Reentry.Uniform2754.HighSource.Rolling

inductive Accepted (value : ℚ) : Prop
  | group
    (order : Named D early.D late.D start b → Equiv.Perm (Fin (Fintype.card a.Away)))
    (g : (D ⊕ early.D) → Cost) (L : List (D ⊕ early.D)) (h : L.Nodup) (all : L.toFinset=univ)
    {m : (↥(Assignment.common start b)) → ℚ} {z : (↥(Assignment.common start b)) → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (R : Finset late.D → ℕ → ℕ → List (ℚ × ℚ))
    (proof : ∀ B : Finset late.D,∀ r ∈ range (Fintype.card (D ⊕ early.D)+1),
      ∀ x ∈ Assignment.rows (univ : Finset (D ⊕ early.D)) (↥(Bᶜ)) (↥B) (↥(Assignment.common start b)) (↥(Assignment.extra start b)) r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers (wholeList (a.batchRow d q0 root score early late (Assignment.pack B x) (order (Assignment.pack B x)))) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ R B r (∑ j ∈ support x,z j)) ∧
      (K.map Prod.fst).prod = a.base*((∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L))
    (valueOK : (∑ B : Finset late.D,∑ r ∈ range (Fintype.card (D ⊕ early.D)+1),
    (∏ i,a.N i) * mix (L.map g)
      (Assignment.bill (Fintype.card (D ⊕ early.D)) (Fintype.card late.D - B.card) B.card (Fintype.card (↥(Assignment.extra start b)))
        r cs (fun i k => mix (R B r k) (rateTable (Fintype.card a.Live)) i)) 0) ≤ value)

  | itemized
    (order : Named D early.D late.D start b → Equiv.Perm (Fin (Fintype.card a.Away)))
    (valueOK : (∑ y : Named D early.D late.D start b,
        (∏ i,(a.centers i).M) *
        mix (wholeList (a.batchRow d q0 root score early late y (order y)))
          (rateTable (Fintype.card a.Live)) 0) ≤ value)

theorem earned (size : Fintype.card H ≤ 78) {value : ℚ}
    (cert : a.Accepted d q0 root score early late value) :
    (∑ x : Named D early.D late.D start b,packet start b early late
      (restored d a.Z a.indexing a.centers q0 root score) x) ≤ value := by
  cases cert with
  | group order g L nodup cover part R proof valueOK =>
    exact (a.groupedCost d q0 root score early late size order g L nodup cover part R proof).trans valueOK

  | itemized order valueOK =>
    refine le_trans ?_ valueOK
    apply sum_le_sum
    intro y _
    have cnt : Fintype.card a.Live + Fintype.card a.Away ≤ 78 := by
      rw [←Fintype.card_congr a.indexing,Fintype.card_sum,Fintype.card_fin] at size
      exact size
    exact (a.realized d q0 root score early late y (order y)).trans
      (everyFlat uniformRank (rankTotal q0) (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
        (fun _ _ => rfl) (fun _ _ => rfl) a.centers _ cnt)

#print axioms earned
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
