import Uniform2754ChainRimWarmBoard
import Uniform2754ChainRimWarmJoin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]

open Signed
variable {g : H → Status} {r : H → Choice} {b : H → Run}
  {D : Type} [Fintype D] [DecidableEq D] {A Z : Chart}



def canonical (ctx : Context) (A Z : Chart) (fees : D ⊕ A.D → Bool → ℚ)
    (L : List (D ⊕ A.D)) (M : List Z.D) :=
  let d := Fintype.card (D ⊕ A.D)
  let e := Fintype.card Z.D
  if (picks A Z).Nonempty then
    evaluate d e ctx.common ctx.extra ctx.dark ctx.recent ctx.active ctx.blocks
      (Assignment.coeff (L.map fun i => padded (earlyK ctx.load d e) (fees i)))
      (duplex (M.map (endPairs ctx d Z M)))
  else 0

theorem canonicalBound (w : ℕ) (cs : List Assignment.Block)
    (A Z : Chart) (fees : D ⊕ A.D → Bool → ℚ) (L : List (D ⊕ A.D)) (M : List Z.D)
    (nd : L.Nodup) (full : L.toFinset=univ) (nd' : M.Nodup) (full' : M.toFinset=univ)
    {v : ℚ} (cap : canonical (context g r b w cs) A Z fees L M ≤ v) :
    Calculated (g:=g) (r:=r) (b:=b) cs w A Z fees v := by
  unfold Calculated
  unfold canonical at cap
  dsimp only at cap ⊢
  split
  · rename_i ok
    rw [if_pos ok] at cap
    let d := Fintype.card (D ⊕ A.D)
    let e := Fintype.card Z.D
    let ctx := context g r b w cs
    let Y := endPairs ctx d Z M
    let X := L.map fun i => padded (earlyK ctx.load d e) (fees i)
    refine ⟨fun B t => cell d e B.card ctx.extra t cs X (M.map (resolve Y B))
      (unpaidList (D:=D) A Z B g r b t) ctx.active,?_,?_⟩
    · intro B t _ _
      have eq : lastClass (H:=H) (D:=D) A Z B w M = resolve Y B := by
        funext i
        unfold lastClass resolve
        split <;> rfl
      refine ⟨L,M,nd,full,nd',full',?_⟩
      rw [eq]
      exact le_rfl
    exact (collapse d ctx.common ctx.extra ctx.dark ctx.recent ctx.active cs X Y M nd' full').le.trans cap
  rename_i off
  rwa [if_neg off] at cap


end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Assignment Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000





variable {T : Type} [DecidableEq T]


variable {G : Type} [Fintype G] [DecidableEq G]

def restPrices (t n H s k : ℕ) := sleepers t n (H-k-s)

theorem cellLift (t : ℕ) (A Y : Vectors) (pa : Safe A) (py : Safe Y) (e s R r n c : ℕ)
    (U : Finset T) (w w' : T → ℚ) (z z' : T → ℕ) (H H' : ℕ)
    (cs cs' : List Assignment.Block)
    (part : Assignment.Partition w z U cs) (part' : Assignment.Partition w' z' U cs')
    (nn : ∀ i ∈ U,0 ≤ w i) (le : ∀ i ∈ U,w i ≤ w' i)
    (higher : ∀ x ∈ U.powerset,H - (∑ i ∈ x,z i) ≤ H' - (∑ i ∈ x,z' i)) :
    cell A.length e s R r cs A Y (restPrices t n H s) c ≤
      cell A.length e s R r cs' A Y (restPrices t n H' s) c := by
  unfold cell
  rw [←adjEntry _ _ _ _ _ _ _ _ _,←adjEntry _ _ _ _ _ _ _ _ _]
  apply mixMono _ pa
  intro i
  unfold bill
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←tally part,←tally part']
  apply sum_le_sum
  intro x hx
  have sub := mem_powerset.mp hx
  by_cases eq : x.card = A.length + (e-s-r)
  · simp only [if_pos eq,mixCat,restPrices]
    have p : ∀ t ∈ x,0 ≤ w t := fun t ht => nn t (sub ht)
    exact mul_le_mul (prod_le_prod p (fun t ht => le t (sub ht)))
      (mixMono _ py _ _ (sleepLe t _ _ (Nat.sub_le_sub_right (higher x hx) _)) _)
      (mixGood py (fun _ => sleepingNN ..) _)
      (prod_nonneg fun t ht => (p t ht).trans (le t (sub ht)))
  simp [eq]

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
  · exact cellLift (n-(N+R)) A _ pa (py B) _ _ R r _ c U w w' z z' H H' cs cs' part part' nn le higher
  exact le_rfl

open Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status} {r : H → Choice} {b : H → Run}
    {D : Type} [Fintype D] [DecidableEq D]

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

