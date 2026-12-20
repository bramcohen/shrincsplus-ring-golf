import Uniform2754IncompleteInjections
import Uniform2754ChainRepairGapPairs
import Uniform2754ChainRepairGapLayout
import Uniform2754ChainRepairGapSplit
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


namespace GapEdges

/-- The source pays for the full width of the unrolled interval. -/
def sourcePrice (z : Tile) :=
  if z.1<10 ∧ (z.2=0 ∨ z.2=size z.1) then max 1 (24 * charge z) else 1

theorem sourceOne (z : Tile) : 1 ≤ sourcePrice z := by
  unfold sourcePrice
  split
  · exact le_max_left ..
  exact le_rfl

def flag (flip : Bool) (t z : Tile) : ℕ :=
  (if (decide (t.2=0)) != flip then 1 else 2) +
  (if (decide (z.2<512)) != flip then 4 else 8)

theorem oriented {t z : Tile} (h : sideOf t z) (flip : Bool) :
    flag flip t z = 6 ∨ flag flip t z = 9 := by
  have := size_pos t.1
  unfold flag sideOf at *
  cases flip <;> split_ifs <;> simp_all <;> omega

theorem tightClip {H : Type} {f : FrameOf} {p : Tapes H} {t i j : ℕ} {x y : ℤ} {a : H}
    (u : f.marker p t i x a) (v : f.marker p t j y a)
    (l : i < j) (h : j≤10) :
    charge (i,x) ≤ sourcePrice (i,x)*aliasFee (j,y) := by
  obtain ⟨e,g⟩ := side u v l h
  have sm := size_pos (9-i)
  have bound : dist y<512 ∧ (dist y).toNat < 2^(9-i) := by
    have z : dist y<512 ∧ dist y < size (9-i) := by unfold dist;omega
    refine ⟨z.1,?_⟩
    have k : ((dist y).toNat:ℤ) < size (9-i) := by omega
    unfold size at k
    exact_mod_cast k
  have hp : 0 ≤ charge (i,x) := by unfold charge;positivity
  have one := sourceOne (i,x)
  rw [aliasFee,mul_min_of_nonneg _ _ (zero_le_one.trans one)]
  apply le_min
  swap
  · have q := (reuse u v l h).2
    have lower : 24 * charge (i,x) ≤ sourcePrice (i,x) := by
      simp only [sourcePrice,if_pos (show i<10 ∧ (x=0 ∨ x=size i) from ⟨by omega,q⟩)]
      exact le_max_right ..
    linarith
  · refine le_trans ?_ (le_mul_of_one_le_left ((aliasNN (j,y)).trans (min_le_left ..)) one)
    unfold raw charge
    simp only [if_pos (show j=10 ∧ dist y<512 from ⟨e,bound.1⟩)]
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    have lg : Nat.log2 (2*(dist y).toNat+1)<10-i := by
      rw [Nat.log2_lt (by omega),show 10-i=9-i+1 by omega,pow_succ]
      omega
    omega

variable {xs : Demand n}

theorem Regular.lastLength (r : Regular xs) :
    (survivors (xs.map forget) (seen xs)).length = (code xs).degree := by
  let l := xs.map forget
  have sub : sources l (seen xs) ⊆ l.toFinset := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact List.mem_toFinset.mpr (r.matching.2.2 u hu).2.1
  have eq : (survivors l (seen xs)).toFinset = l.toFinset \ sources l (seen xs) := by
    ext t
    simp [survivors]
  have nd : (survivors l (seen xs)).Nodup := r.nd.filter _
  have card := congrArg Finset.card r.firsts
  rw [card_image_of_injOn r.headInj,card_sdiff_of_subset r.subset] at card
  change (survivors l (seen xs)).length = (owners xs).card
  rw [←List.toFinset_card_of_nodup nd,eq,card_sdiff_of_subset sub,sources,
    card_image_of_injOn r.matching.2.1,card]

theorem Regular.tightPair (r : Regular xs) {a} (m : a∈repeatedSet xs) :
    charge (home xs a) ≤ sourcePrice (home xs a) * aliasFee (here xs a) := by
  obtain ⟨f,p,t,e⟩ := r.valid
  obtain ⟨u,w,lt⟩ := lateSpec m
  obtain ⟨b,g,_⟩ := headSpec a (mem_filter.mp m).1
  have h := (e _ b).2
  have v := (e _ u).2
  rw [g] at h
  rw [w] at v
  exact tightClip h v lt (Nat.le_of_lt_succ (e _ u).1)

theorem Regular.tightCost (r : Regular xs) :
    (1/2:ℚ)^extraBits xs ≤ (∏ a∈owners xs,sourcePrice (home xs a)) * ∏ z∈seen xs,aliasFee z := by
  unfold extraBits seen
  rw [←prod_pow_eq_pow_sum,prod_image r.inj]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (prod_le_prod_of_subset_of_one_le (show repeatedSet xs ⊆ owners xs from filter_subset _ _)
      (fun a _ => le_trans (by norm_num) (sourceOne (home xs a))) (fun a _ _ => sourceOne _))
    (prod_nonneg fun _ _ => aliasNN _))
  rw [←prod_mul_distrib]
  exact prod_le_prod (fun _ _ => by positivity) (fun _ h => r.tightPair h)

#print axioms Regular.lastLength
#print axioms Regular.tightCost
#print axioms oriented
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
