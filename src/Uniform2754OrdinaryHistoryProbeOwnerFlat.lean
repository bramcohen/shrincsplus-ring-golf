import Uniform2754OrdinaryHistoryProbeOwnerExpansion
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
section
namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

theorem valueLow (a : BidRow I p w q) (i : I) : ((a.pool i).card:ℚ) ≤ a.mass i := by
  let t : SampleIndex := ⟨⟨[false,false,false,false],(Tree.memWords _ _).mpr rfl⟩,
    ⟨[false,false,false,false],(Tree.memWords _ _).mpr rfl⟩,(false,false,⟨0,⟨0,by decide⟩⟩),0,0⟩
  exact ((a.asBlend t).row i).law.mass.trans (a.major i)

theorem rowLow (a : BidRow I p w q) : 0 ≤ a.M :=
  sum_nonneg fun i hi => mul_nonneg (a.low i hi) ((Nat.cast_nonneg _).trans (valueLow a i))

theorem drawsCap (v : Vector11 → ℚ) (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (L : List (BidRow I p w q)) (f : List (Blend.Draw X Vector11) → ℚ)
    (bound : ∀ y,f y ≤ 1) :
    BidRow.draws v L f ≤ (L.map BidRow.M).prod := by
  induction L generalizing f with
  | nil => exact bound []
  | cons a L ih =>
    let m := (L.map BidRow.M).prod
    have mp : 0 ≤ m := List.prod_nonneg (fun z hz => by
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hz
      exact rowLow d)
    rw [BidRow.draws,List.map_cons,List.prod_cons,BidRow.M,sum_mul]
    apply sum_le_sum
    intro i hi
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (a.low i hi)
    refine le_trans (b:=∑ _ ∈ a.pool i ×ˢ (univ : Finset PhysicalRanks.Column),m/1020) ?_ ?_
    · apply sum_le_sum
      intro z _
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine le_trans (b:=∑ j,v j*m) ?_ ?_
      · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (ih _ (fun y => bound ((z.1,z.2,j)::y))) (low _)
      rw [←sum_mul,tot,one_mul]
    rw [sum_const,nsmul_eq_mul,card_product,card_univ,PhysicalRanks.cardColumn,Nat.cast_mul]
    refine le_trans (b:=((a.pool i).card:ℚ)*m) ?_ (mul_le_mul_of_nonneg_right (valueLow _ _) mp)
    norm_num
    <;> linarith

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

variable [Fintype N] [DecidableEq N]
theorem centersPaid (C : N → Center.Row p w) :
    ((Center.pool C).card:ℚ) ≤ ∏ i,(C i).M := by
  rw [Center.pool,Fintype.card_piFinset,Nat.cast_prod]
  exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => sparseCount (C i).cap

theorem samplesSum :
    (∑ _ : SampleIndex,Pool.scale 0) = 1 := by
  have wd : (Tree.words 4).card = 16 := by decide +kernel
  rw [sum_const,card_univ,nsmul_eq_mul]
  have h (A B D : Type) [Fintype A] [Fintype B] [Fintype D] :
      Fintype.card (A × A × B × D × D)=
      Fintype.card A*(Fintype.card A*(Fintype.card B*(Fintype.card D*Fintype.card D))) := by
    simp only [Fintype.card_prod]
  rw [h (↥(Tree.words 4)) PhysicalRanks.Column (Fin 2025),Fintype.card_coe,
    wd,Fintype.card_fin,PhysicalRanks.cardColumn]
  norm_num [Pool.scale]

theorem independentMass (v : Vector11 → ℚ) (tot : ∑ j,v j=1) :
    (∑ y : N → Rim.Draw Vector11,Rim.drawMass v y) = 1 := by
  have m : (∑ x : Rim.Draw Vector11,v x.2/1020)=1 := by
    rw [Fintype.sum_prod_type]
    simp only [←sum_div,tot,sum_const,card_univ,PhysicalRanks.cardColumn,nsmul_eq_mul]
    norm_num
  have h := Fintype.prod_sum (fun (_ : N) (x : Rim.Draw Vector11) => v x.2/1020)
  unfold Rim.drawMass
  simpa only [m,prod_const_one] using h.symm

theorem sampleMass (v : Vector11 → ℚ) (tot : ∑ j,v j=1) :
    (∑ z : SampleIndex × (N → Rim.Draw Vector11),Pool.scale 0 * Rim.drawMass v z.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [←mul_sum, independentMass v tot,mul_one,samplesSum]

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

variable [Fintype N] [DecidableEq N]

theorem raw (v : Vector11 → ℚ) (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (C : N → Center.Row p w) (a : Fin n → BidRow I p w q) :
    direct v C a ≤ (∏ i,(C i).M) * ((List.ofFn a).map BidRow.M).prod := by
  let m := ((List.ofFn a).map BidRow.M).prod
  have mp : 0 ≤ m := List.prod_nonneg (fun z hz => by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hz
    exact rowLow b)
  have ms := sampleMass (N:=N) v tot
  let D := SampleIndex × (N → Rim.Draw Vector11)
  refine le_trans (b:=∑ z : D,(Pool.scale 0 * Rim.drawMass v z.2) *
    ((∏ i,(C i).M)*m)) ?_ (by rw [←sum_mul,ms,one_mul])
  unfold direct
  apply sum_le_sum
  intro z _
  have lowZ : 0 ≤ Pool.scale 0 * Rim.drawMass v z.2 :=
    mul_nonneg (by unfold Pool.scale; positivity)
      (by unfold Rim.drawMass;apply prod_nonneg; intro i _; exact div_nonneg (low _) (by norm_num))
  apply mul_le_mul_of_nonneg_left _ lowZ
  refine le_trans (b:=∑ _ ∈ Center.pool C,m) ?_
    (by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (centersPaid C) mp)
  apply sum_le_sum
  intro x _
  let f := fun y => if Center.suffix (routed (futureRouting q) z.1)
      (fun u => (z.2 u).1) (fun u => (z.2 u).2)
      p (Pool.target (futureTargets w q) z.1) x y then (1:ℚ) else 0
  refine le_trans ?_ (drawsCap v tot low (List.ofFn a) f
    (fun y => by unfold f; split <;> norm_num))
  rw [productDraw]
  apply le_of_eq
  apply sum_congr rfl
  intro y _
  simp only [f,exactSuffix]

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Signed Reentry.Uniform2754.HighSource.Rolling

def pulse0 (n : ℕ) : ℚ := if n=0 then 1 else 0

theorem pulseMix (L : List (ℚ × ℚ)) (i : ℕ) :
    mix L pulse0 i = if i=0 then (L.map Prod.fst).prod else 0 := by
  induction L generalizing i with
  | nil => simp [mix,pulse0]
  | cons a L ih =>
    rw [mix,ih,ih]
    by_cases h : i=0 <;> simp [h]

theorem restCap (L : List (BidRow I p w q)) :
    0 ≤ (L.map BidRow.M).prod ∧
    (L.map BidRow.M).prod ≤ ((receiptRest L).map Prod.fst).prod := by
  induction L with
  | nil => simp [receiptRest]
  | cons a L ih =>
    rw [receiptRest,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    have p := rowLow a
    exact ⟨mul_nonneg p ih.1,mul_le_mul (le_max_left _ _) ih.2 ih.1 (p.trans (le_max_left _ _))⟩

theorem headCap (a : BidRow I p w q) (L : List (BidRow I p w q)) :
    ((a::L).map BidRow.M).prod ≤ mix (receipt a L) pulse0 0 := by
  rw [pulseMix,if_pos rfl,receipt,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
  exact mul_le_mul (le_max_left _ _) (restCap L).2 (restCap L).1
    ((rowLow a).trans (le_max_left _ _))

def rateTable (c : ℕ) := if 6 ≤ c then pulse0 else positiveParts 0 (RimArithmetic.transfer c)

theorem rateLow (c i : ℕ) : 0 ≤ rateTable c i := by
  rw [rateTable]
  split
  · unfold pulse0;split <;> norm_num
  exact le_max_left _ _

variable [Fintype N] [DecidableEq N]
theorem flat (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : Fin (n+1) → BidRow I p w q)
    (size : Fintype.card N + (n+1) ≤ 78) :
    direct v C a ≤ (∏ i,(C i).M) *
      Signed.mix (receipt (a 0) (List.ofFn fun i : Fin n => a i.succ))
        (rateTable (Fintype.card N)) 0 := by
  rw [rateTable]
  split
  · refine (raw v tot low C a).trans (mul_le_mul_of_nonneg_left ?_
      ((Nat.cast_nonneg _).trans (centersPaid C)))
    rw [List.ofFn_succ]
    exact headCap _ _
  exact expanded v tot low left right C a size

end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
