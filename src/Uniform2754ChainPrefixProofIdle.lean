import Uniform2754ChainPrefixProofInterpolate
import Uniform2754ChainPrefixProofJointCost
import Uniform2754ChainRepairGapClipGrow
import Uniform2754ChainPrefixProofCanonical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}



theorem quiet (b : Fin 11) (c : ℕ) (a : Fin (radix b.val)) (x : Masks.Mask) :
    stripAt b c (.plain .dark) a x = 1 := by
  have e (z : Fin (radix b.val)) : clearAt b c (.plain .dark) z a x := by
    intro i _
    simp [Choice.run,Run.atSlot,Event.bid]
  simp only [stripAt,Masks.ind,e,if_true]
  letI : Nonempty (Fin (radix b.val)) := ⟨a⟩
  exact avgConst _

theorem vacant (b : Fin 11) (c u : ℕ) (f : Bits 4) (a : Fin (radix b.val))
    (x : Masks.Mask) (X : ℚ) :
    Single.single u b.val f none .pending none c
      (fun r => stripAt b c r a x * singleStay r X) = 1 := by
  let h := fun r => shortRaw b.val c .pending none r * (stripAt b c r a x * singleStay r X)
  have hs : h (.plain .dark) = 1 := by
    simp [h,shortRaw,band,Choice.shape,quiet,Masks.ind,admits,basePrice,singleStay]
  have hz (s : Bool) :
      (((activeRuns (starts u b.val) s).map Choice.plain).map h).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨a',ha',rfl⟩ := List.mem_map.mp hy
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha'
    obtain ⟨i,_,hri⟩ := List.mem_flatMap.mp hr
    have ne : r ≠ .dark := by
      intro e;subst r;simp [inRuns] at hri
    simp [h,shortRaw,band,Status.live,Choice.shape,ne]
  let L := offers .pending u b.val f none
  have e : (∑ i : Fin L.length, h (L.get i)) = (L.map h).sum := by
    have v : (List.ofFn L.get).map h = L.map h := by rw [List.ofFn_get]
    rw [←v,List.map_ofFn,List.sum_ofFn];rfl
  refine e.trans ?_
  change (((Run.dark :: (activeRuns (starts u b.val) false ++ activeRuns (starts u b.val) true)).map
    Choice.plain).map h).sum = _
  simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append,hz,hs,add_zero]

theorem constantLoad (b : Fin 11) (c u k : ℕ) (f : Bits 4) (d m : Mask)
    (V : ℕ → ℚ) (X : ℚ) (p : Bool → ℕ) (n : ℕ) :
    atPoint b c u k f d m V X p n = atPoint b c u k f d m V X p 0 := by
  simp only [atPoint,Single.tallyProduct,Single.stripeProduct,vacant,one_pow]

#print axioms constantLoad
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}

def profile (b : Fin 11) (c u k : ℕ) (d m : Mask) (X : ℚ) (p : Bool → ℕ) :=
  avg fun x => atPoint b c u k (stencil b.val x) d m (fun _ => 1) X p 0

theorem factorPoint (b : Fin 11) (c u k : ℕ) (f : Bits 4) (d m : Mask)
    (V : ℕ → ℚ) (X : ℚ) (p : Bool → ℕ) (n : ℕ) :
    atPoint b c u k f d m V X p n = V (k+p false+p true) *
      atPoint b c u k f d m (fun _ => 1) X p 0 := by
  rw [constantLoad,atPoint,atPoint,←avgTimes]
  apply congrArg avg
  funext t
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  ring

def scan (E : Expansion n Y) (b : Fin 11) (c u k : ℕ) (i : Bool) (p : Bool → ℕ) :=
  ∑ d : Mask, Masks.ind (fits c d) * ∑ t,
    E.factor (needMask i d) t (k+p false+p true) *
      profile b c u k d (needMask i d) (E.base t) p

theorem readScan (E : Expansion n Y) (b : Fin 11) (c u k : ℕ) (i : Bool) (p : Bool → ℕ) :
    avg (fun x => interpolate E b c u k (stencil b.val x) i p) = scan E b c u k i p := by
  unfold interpolate scan profile
  simp_rw [factorPoint b c u k _ _ _ _ _ _ n]
  simp only [avgSeries,avgTimes]

open Matrix
def component (n : ℕ) (b : Fin 11) (c u k : ℕ) (d m : Mask) (p : Bool → ℕ) (s : Fin (n+1)) :=
  ∑ t : Fin (n+1), (vandermonde (fun j : Fin (n+1) => (j.val:ℚ)))⁻¹ s t *
    profile b c u k d m t.val p

theorem linearPrice (n : ℕ) (Y : Pay) (b : Fin 11) (c u k : ℕ) (i : Bool) (p : Bool → ℕ) :
    scan (canonical n Y) b c u k i p =
      ∑ d : Mask, Masks.ind (fits c d) * ∑ s : Fin (n+1),
        Y (needMask i d) (k+p false+p true) s.val * component n b c u k d (needMask i d) p s := by
  unfold scan component
  apply sum_congr rfl
  intro d _
  apply congrArg (Masks.ind (fits c d) * ·)
  simp only [canonical,vecMul,dotProduct,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

#print axioms linearPrice
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
