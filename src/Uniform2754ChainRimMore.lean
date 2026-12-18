import Uniform2754ChainRimCompare
import Uniform2754ChainRimDuplex
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Assignment Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000





variable {T : Type} [DecidableEq T]


variable {G : Type} [Fintype G] [DecidableEq G]

theorem evalLift (A : Vectors) (M : List G) (y : G → Cost × Cost)
    (nd : M.Nodup) (full : M.toFinset=univ) (pa : Safe A)
    (py : ∀ B,Safe (M.map (resolve y B))) (N R n c : ℕ)
    (U : Finset T) (w w' : T → ℚ) (z z' : T → ℕ) (H H' : ℕ)
    (cs cs' : List Assignment.Block)
    (part : Assignment.Partition w z U cs) (part' : Assignment.Partition w' z' U cs')
    (nn : ∀ i ∈ U,0 ≤ w i) (le : ∀ i ∈ U,w i ≤ w' i)
    (higher : ∀ x ∈ U.powerset,H - (∑ i ∈ x,z i) ≤ H' - (∑ i ∈ x,z' i)) :
    evaluate A.length (Fintype.card G) N R n H c cs (coeff A) (duplex (M.map y)) ≤
    evaluate A.length (Fintype.card G) N R n H' c cs' (coeff A) (duplex (M.map y)) := by
  rw [←collapse _ _ _ _ _ _ _ _ y M nd full,←collapse _ _ _ _ _ _ _ _ y M nd full]
  dsimp only [postedPart]
  refine sum_le_sum fun i _ => sum_le_sum fun B _ => sum_le_sum fun r _ => ?_
  split
  · exact cellLift A _ pa (py B) _ _ R r _ c U w w' z z' H H' cs cs' part part' nn le higher
  exact le_rfl

open Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status} {r : H → Choice} {b : H → Run}
    {D : Type} [Fintype D] [DecidableEq D]

def aged (g : H → Status) (r : H → Choice) (b : H → Run) (j : darkLabels g r b) :=
  match status g r b j.val with
  | .released 6 _ _ _ => 1
  | _ => high g r b j

theorem ageMore (j : darkLabels g r b) : high g r b j ≤ aged g r b j := by
  unfold aged
  split
  · unfold high; split <;> omega
  exact le_rfl

theorem ratesSafe (k : ℕ) (f : Bool → ℚ) (p : 0 ≤ f true) :
    0 ≤ (padded k f).1 ∧ 0 ≤ (padded k f).2 :=
  ⟨le_max_of_le_right (mul_nonneg (Nat.cast_nonneg _) p),p⟩

theorem lastSafe (ctx : Context) (d : ℕ) (Z : Chart) (M : List Z.D) (B : Finset Z.D) :
    Safe (M.map (resolve (endPairs ctx d Z M) B)) := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  unfold resolve
  split
  · apply ratesSafe
    exact div_nonneg (sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (feeNN ..)) (by norm_num)
  apply ratesSafe
  exact sum_nonneg fun t _ => feeNN ..

theorem canonicalLift (h : Clear g r b) (d : Fin 4) (w : ℕ)
    (A Z : Chart) (fees : D ⊕ A.D → Bool → ℚ) (L : List (D ⊕ A.D)) (M : List Z.D)
    (nd : L.Nodup) (full : L.toFinset=univ) (nd' : M.Nodup) (full' : M.toFinset=univ)
    (pos : ∀ i, 0 ≤ fees i true)
    (payment : ↥(Assignment.common r b) → ℚ)
    (le : ∀ n,charge g r b d n ≤ payment n)
    (cs : List Assignment.Block)
    (part : Assignment.Partition payment (fun n => aged g r b (pool h n)) univ cs)
    {v : ℚ}
    (cap : canonical { context g r b w cs with recent := ∑ j,aged g r b j } A Z fees L M ≤ v) :
    Calculated (g:=g) (r:=r) (b:=b) (buckets h d) w A Z fees v := by
  refine canonicalBound w _ _ _ _ L M nd full nd' full' (le_trans ?_ cap)
  unfold canonical
  dsimp only
  split
  · let ctx := context g r b w cs
    let X := L.map fun i => padded (earlyK ctx.load (Fintype.card (D ⊕ A.D)) (Fintype.card Z.D)) (fees i)
    have len : X.length = Fintype.card (D ⊕ A.D) := by
      unfold X
      rw [List.length_map,←List.toFinset_card_of_nodup nd,full,card_univ]
    have pa : Safe X := by
      intro p hp
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      exact ratesSafe _ _ (pos i)
    have bd := evalLift X M _ nd' full' pa (lastSafe ctx (Fintype.card (D ⊕ A.D)) Z M)
      ctx.common ctx.extra ctx.dark ctx.active univ _ payment _ _ (∑ j, high g r b j) (∑ j, aged g r b j) _ cs
      (ChainRim.partition h d) part (fun _ _ => by unfold charge;positivity)
      (fun i _ => le i) (fun x _ => remainderLift (pool h) (high g r b) (aged g r b) ageMore x)
    rw [len] at bd
    exact bd
  exact le_rfl

#print axioms canonicalLift
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
