import Uniform2754HighSourceEncodedSparseBook
import Uniform2754HighSourceRollingShortPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

def cappedSeed (K : ℕ) : Table := seed fun k h =>
  if k<K then (prices sparseTuned) (terminal k h) else if h=0 then 1 else 0

def massProduct (A : List (ℚ × ℚ)) := (A.map Prod.fst).prod

theorem lowSeed {K k : ℕ} (lo : k<K) (A : List (ℚ × ℚ)) :
    ordered (cappedSeed K) k A = ordered (prices sparseTuned) k A := by
  simp only [ordered,cappedSeed,atSeed,if_pos lo]

theorem dropPositive {K k : ℕ} (big : K≤k) (A : List (ℚ × ℚ)) (i : ℕ) (hi : 0 < i) :
    Signed.mix A (fun h => h.factorial * cappedSeed K (terminal k h)) i=0 := by
  induction A generalizing i with
  | nil => simp [Signed.mix,cappedSeed,atSeed,if_neg (not_lt.mpr big),hi.ne']
  | cons a L ih => rw [Signed.mix,ih i hi,ih (i+1) (by omega),mul_zero,mul_zero,add_zero]

theorem flatSeed {K k : ℕ} (big : K≤k) (A : List (ℚ × ℚ)) :
    ordered (cappedSeed K) k A = massProduct A := by
  unfold ordered massProduct
  induction A with
  | nil => simp [Signed.mix,cappedSeed,atSeed,if_neg (not_lt.mpr big)]
  | cons a L ih =>
    rw [Signed.mix,ih,dropPositive big L 1 (by decide),mul_zero,add_zero,List.map_cons,List.prod_cons]
#print axioms flatSeed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 16000
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {X J I : Type} [Fintype J] {w : Path} {p : X → Path} (v : J → ℚ)

namespace Blend
theorem massNN (a : Blend I p w) : 0≤a.M :=
  sum_nonneg fun i hi => mul_nonneg (a.low i hi)
    ((Nat.cast_nonneg _).trans ((a.row i).law.mass.trans (a.row i).mass))

theorem spinMass (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (L : List (Blend I p w)) (f : List (Draw X J) → ℚ) (le : ∀ y,f y≤1) :
    spin v L f ≤ (L.map Blend.M).prod := by
  induction L generalizing f with
  | nil => exact le []
  | cons a L ih =>
    let B := (L.map Blend.M).prod
    have bn : 0≤B := by
      apply List.prod_nonneg
      intro x hx
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      exact massNN a
    rw [spin,List.map_cons,List.prod_cons,Blend.M,sum_mul]
    apply sum_le_sum
    intro i hi
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (a.low i hi)
    let U := (a.row i).pool ×ˢ (univ : Finset PhysicalRanks.Column)
    refine le_trans (b:=∑ _ ∈ U,B/1020) ?_ ?_
    · apply sum_le_sum
      intro z _
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine le_trans (b:=∑ j,v j*B) ?_ ?_
      · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (ih _ (fun _ => le _)) (low j)
      rw [←sum_mul,tot,one_mul]
    rw [sum_const,nsmul_eq_mul]
    unfold U
    rw [card_product,card_univ,PhysicalRanks.cardColumn,Nat.cast_mul,Nat.cast_ofNat]
    refine le_trans (b:=((a.row i).pool.card:ℚ)*B) ?_ ?_
    · exact le_of_eq (by ring)
    exact mul_le_mul_of_nonneg_right ((a.row i).law.mass.trans (a.row i).mass) bn

theorem massEq (L : List (Blend I p w)) :
    massProduct ((L.map Blend.fees).map unspent)=(L.map Blend.M).prod := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    unfold massProduct at *
    simp only [List.map_cons,List.prod_cons,ih,unspent,fees,sub_add_cancel]
end Blend

namespace Center
variable {N T : Type} [Fintype N] [DecidableEq N] [Fintype T]

theorem poolMass (C : N → Row p w) :
    ((pool C).card:ℚ) ≤ ∏ i,(C i).M := by
  unfold pool
  rw [Fintype.card_piFinset,Nat.cast_prod]
  exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => sparseCount (C i).cap

theorem rollFlat (K : ℕ) (big : K≤Fintype.card N) (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (m : T → ℚ) (pos : ∀ t,0 ≤ m t)
    (target : T → Path) (C : ∀ t,N → Row p (target t))
    (L : ∀ t,List (Blend I p (target t)))
    (A : List (ℚ × ℚ)) (common : ∀ t,(L t).map Blend.fees=A)
    (mass : ∑ t,m t*(∏ i,(C t i).M) ≤ 1)
    (gn : 0 ≤ massProduct (A.map unspent))
    (f : T → (N → X) → List (Blend.Draw X J) → ℚ) (le : ∀ t x y,f t x y≤1) :
    (∑ t,m t * ∑ x ∈ pool (C t),Blend.spin v (L t) (f t x)) ≤
      Uniform2754.HighSource.Rolling.ordered (cappedSeed K) (Fintype.card N) (A.map unspent) := by
  rw [flatSeed big]
  let V := massProduct (A.map unspent)
  refine le_trans (b:=(∑ t,m t*(∏ i,(C t i).M))*V) ?_
    ((mul_le_mul_of_nonneg_right mass gn).trans_eq (one_mul _))
  rw [sum_mul]
  apply sum_le_sum
  intro t _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pos t)
  refine le_trans (b:=∑ _ ∈ pool (C t),V) ?_ ?_
  · apply sum_le_sum
    intro x _
    unfold V
    rw [←common t,Blend.massEq]
    exact Blend.spinMass v tot low (L t) (f t x) (le t x)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (poolMass (C t)) gn
#print axioms rollFlat
end Center
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam
