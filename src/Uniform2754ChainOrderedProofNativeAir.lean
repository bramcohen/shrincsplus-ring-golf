import Uniform2754ChainOrderedProofNativeTail
import Uniform2754ChainOrderedProofCarrier40
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d : ℕ} {S : Finset Ticket}

namespace Fourth
open Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins Coins.Forty PhysicalRanks Paired

variable {X : Type}

namespace Batch40
variable (D : Batch40 n X) (w : Path)



variable {m : ℕ}
local notation "Pop" => Reentry.Uniform2754.HighSource.LateCount.Full.Population
theorem plainTailNative (v : Pop k n p.val x) (i : Fin n) (lo : 36≤p.val) (hi : p.val<40)
    (gen : TailStable v)
    (r : Run) (h : r.valid) (ne : r≠.dark) (y : Site × Col) :
    ((((batchOf (v.H i)).filter fun a => Models (Event.path k a) (Event.path k x) 40 r).filter
      (fun a => closeTag k a=y)).card:ℚ) ≤
      ((batchOf (v.H i)).card:ℚ)*premium v i (r.atSlot 0).central * directMass r 1/Fintype.card Col := by
  let T := (batchOf (v.H i)).filter fun a => Models (Event.path k a) (Event.path k x) 40 r
  have closed : closedAt k 44 T := by
    intro a ha c h
    refine mem_filter.mpr ⟨Close.quietNative v gen i _ (mem_filter.mp ha).1 c h,?_⟩
    have same : same44 (Event.path k (finishColumn k a c)) (Event.path k a) :=
      ⟨fun _ m => Ordered.paintSite k a (draw k a).2.1 c m,fun _ m => Ordered.paintTurn k a (draw k a).2.1 c m⟩
    exact (same44.models (le_refl 40) same ⟨fun _ _ => rfl,fun _ _ => rfl⟩).mpr (mem_filter.mp ha).2
  have sep : separates k 44 (columnAt k) := by
    intro a b e
    exact ⟨Or.inr (congrArg Prod.fst e),congrArg Prod.snd e⟩
  refine le_trans (inspectColumn (columnAt k) sep closed (filter_subset _ _) ?_) ?_
  · intro a ha z hz
    exact congrArg Prod.snd ((mem_filter.mp ha).2.trans (mem_filter.mp hz).2.symm)
  rw [Nat.sub_self,pow_zero,mul_one]
  exact div_le_div_of_nonneg_right (plainRun v i lo hi r h ne) (Nat.cast_nonneg _)



theorem plainEdgeNative (v : Pop k n p.val x) (i : Fin n) (lo : 36≤p.val) (hi : p.val<40)
    (gen : TailStable v)
    (y : Site × Col) (ok : Reentry.Partial.allowed ((Event.path k x).site 44) false y.1) :
    (((awaySet v x i).filter (fun a => closeTag k a=y)).card:ℚ) ≤
      ((batchOf (v.H i)).card:ℚ)*premium v i false/Fintype.card Col := by
  let T := (awaySet v x i).filter (fun a => closeTag k a=y)
  rcases T.eq_empty_or_nonempty with empty|⟨a,ha⟩
  · change (T.card:ℚ) ≤ _
    rw [empty,card_empty,Nat.cast_zero]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (premiumNN v _ _)) (Nat.cast_nonneg _)
  have live : (Event.path k a).site 44 ∈ PhysicalRanks.regions ((Event.path k x).site 44) := by
    rw [show (Event.path k a).site 44=y.1 from congrArg Prod.fst (mem_filter.mp ha).2]
    change y.1 ∈ PhysicalRanks.regions ((Event.path k x).site 44) at ok
    exact ok
  have ne : (Event.path k a).site 44 ≠ (Event.path k x).site 44 :=
    by intro eq; rw [eq] at live; exact (PhysicalRanks.regionEnd ((Event.path k x).site 44)).1 live
  have real : v.H i a := (takeTicket _ _).mp (mem_filter.mp (mem_filter.mp ha).1).1
  have old : i∉v.C := by
    intro c
    exact ne (closeOuter (v.center i c _ real) (by omega) (by omega) live)
  rw [premium,if_neg (by decide : ¬false=true),if_neg old]
  have age := outerAge v i (fun _ => a) real (by omega) live ne
  have coeff : Close.pointRate (begins v i) ≤ ratePer v i := by
    unfold Close.pointRate ratePer guardUnits
    rw [billEq,max_eq_right age]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)
  have q := Close.plainPrice (freeFresh v i) ((beginsUpper v i).trans (by omega))
      (Close.quietNative v gen i) y
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (q.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left coeff (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
  exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩


theorem unmarkedNative (v : Pop k n p.val x) (i : Fin n) (lo : 36≤p.val) (hi : p.val<40)
    (gen : TailStable v)
    {m : ℕ} (D : Batch40 m Ticket) (q : Fin m)
    (u : D.U q=batchOf (v.H i)) (path : D.path q=Event.path k) (col : D.color q=columnAt k)
    (fee : ∀ z,D.cash q z=((batchOf (v.H i)).card:ℚ)*plainRate v i z) :
    D.Price (Event.path k x) q := by
  constructor
  · intro z;rw [fee];exact mul_nonneg (Nat.cast_nonneg _) (ratePos v _ _)
  · rw [absent,u,path,fee,plainRate]
    split
    next c => exact currentAway v ⟨rfl,rfl,fun _ _ => rfl⟩ (by omega) (by omega) i c
    rw [mul_one];exact Nat.cast_le.mpr (card_filter_le ..)
  · intro r h ne
    rw [flight,u,path,linePrice,fee]
    exact plainRun v i lo hi r h ne
  · intro e hs
    simp only [absent,u,path,col,fee]
    exact plainPin v i lo hi e hs
  · intro r h ne y _
    simp only [flight,tag,u,path,col,linePrice,fee]
    exact plainTailNative v i lo hi gen r h ne y
  · intro y ok
    simp only [absent,tag,u,path,col,fee]
    exact plainEdgeNative v i lo hi gen y ok

theorem actualSoundNative (v : Pop k n p.val x) (e : realization k x p.val (span p.val) b xs)
    (lo : 36≤p.val) (hi : p.val<40) (gen : TailStable v)
    (f : Fin m ↪ Fin n) :
    (actual (p:=p) v xs f).Sound (Event.path k x) := by
  apply ready
  intro i
  by_cases z : f i ∈ owners xs
  · have mz := (headSpec (f i) z).1
    have top := (Cover.Band.Trail.after _ e _ mz).1.1
    change (heads xs (f i)).i < min 11 (45-p.val) at top
    have bound (a : Cover.Mark (Fin n)) (h : a∈xs) (j : a.key=f i) :
        p.val+1+a.i ≤ p.val+1+(heads xs (f i)).i := by
      have small : a.i < min 11 (45-p.val) := (Cover.Band.Trail.after _ e _ h).1.1
      rcases atMostTwo e (span_le _) (f i) z a h j with ha|⟨_,l,_⟩
      · rw [ha]
      omega
    refine shadow lo hi ?_ (by omega : p.val+1+(heads xs (f i)).i≤45)
      (markedClosedNative v gen e _ bound) _ i rfl ?_ ?_ ?_
    · exact markedFree v e (by unfold span;omega) _ _ (fun a h j => by have := bound a h j;omega)
    · simp only [actual,Function.comp_apply,teamPath,if_pos z]
    · simp only [actual,Function.comp_apply,teamColor,if_pos z]
    intro s
    simp only [actual,populationBatch,activePrice,if_pos z]
  have unmarkedEq : marked v xs (f i)=v.H (f i) := by
    funext t
    exact propext ⟨And.left,fun q => ⟨q,fun a h eq => False.elim (z (eq ▸ owns h))⟩⟩
  refine unmarkedNative v (f i) lo hi gen _ i ?_ ?_ ?_ ?_
  · simp only [actual,populationBatch,Function.comp_apply,unmarkedEq]
  · simp only [actual,Function.comp_apply,teamPath,if_neg z]
  · simp only [actual,Function.comp_apply,teamColor,if_neg z]
  intro s
  simp only [actual,populationBatch,unmarkedEq,activePrice,if_neg z]

theorem raw_leNative (v : Pop k n p.val x) (e : realization k x p.val (span p.val) b xs)
    (lo : 36≤p.val) (hi : p.val<40) (gen : TailStable v)
    (z : Cover.Mark (Fin n)) (stop : xs.getLast?=some z) :
    raw (populationBatch v xs) k x ≤
      (∏ i,((populationBatch v xs i).card:ℚ))*slice (p:=p) v xs z := by
  let f := chosen xs z
  let D := actual (p:=p) v xs f
  let F := fun a => avg (fun R => avg (fun c => Masks.ind (D.result (Event.path k x) a R c)))
  have nn (a) : 0 ≤ F a := by
    unfold F avg Masks.ind
    refine div_nonneg (sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => ?_)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    split <;> norm_num
  unfold slice
  rw [←factorCost]
  refine le_trans ?_ ((subsetBill f (populationBatch v xs) F nn).trans
    (mul_le_mul_of_nonneg_left (pooled (actualSoundNative v e lo hi gen f) (actualAgree _ _ _))
      (prod_nonneg fun _ _ => Nat.cast_nonneg _)))
  apply sum_le_sum
  intro a ha
  have re := drawAvg f (fun R => avg (fun c => Masks.ind (D.result (Event.path k x) (a ∘ f) R c)))
  have id := drawAvg (Function.Embedding.refl _) (fun R => avg (fun c =>
    Masks.ind (D.result (Event.path k x) (a ∘ f) R c)))
  change terminalBatch k x a ≤ F (a ∘ f)
  refine le_trans ?_ (le_of_eq (re.trans id.symm))
  refine avgMono fun R => avgMono fun c => indicMono fun hit => ?_
  have u := transport v e lo hi stop a ha f (represented z) R c hit
  have A : shadowPath k x p xs a ∘ f=(fun i => D.path i ((a ∘ f) i)) := by
    funext i
    simp only [shadowPath,Function.comp_apply,D,actual,teamPath]
    split <;> rfl
  have B : shadowGuard k x p xs a ∘ f=(fun i => PhysicalRanks.decode i (D.tag i ((a ∘ f) i))) := by
    funext i
    simp only [shadowGuard,shadowPath,Function.comp_apply,D,actual,teamPath,teamColor,Batch40.tag]
    split <;> rfl
  rw [A,B] at u
  exact u

theorem pricedNative (v : Pop k n p.val x) {d : Fin 9} (hx : xs∈batches (p:=p) v d)
    (lo : 36≤p.val) (hi : p.val<40) (gen : TailStable v) :
    raw (populationBatch v xs) k x / Fintype.card (Bucket n) ≤
      probability (Reentry.Uniform2754.HighSource.history v.H) * costOf (p:=p) v xs := by
  obtain ⟨len,b,real,e⟩ := batchSpec v hx
  have ne : xs≠[] := by intro q;rw [q,List.length_nil] at len;omega
  have stop := List.getLast?_eq_some_getLast ne
  refine le_trans (div_le_div_of_nonneg_right (raw_leNative v e lo hi gen _ stop) (Nat.cast_nonneg _)) ?_
  rw [mul_div_right_comm]
  change (∏ i,((batchOf (marked v xs i)).card:ℚ))/Fintype.card (Bucket n) * _ ≤ _
  rw [massFraction,costOf,stop]
  exact le_trans (mul_le_mul_of_nonneg_right (markedBound v (span_le _) (by unfold span;omega) real e)
    (menuNN (p:=p) v _ _)) (le_of_eq (by ring))

#print axioms pricedNative
end Batch40
end Fourth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
