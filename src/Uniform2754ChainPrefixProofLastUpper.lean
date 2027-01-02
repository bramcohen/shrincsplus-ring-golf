import Uniform2754ChainPrefixProofShortBook
import Uniform2754ChainRepairGapClipSingle
import Uniform2754ChainRepairGapClipGrow
import Uniform2754ChainPrefixProofRewind
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.Radix
variable {N : ℕ}

def diffAt (F : Bool → ℕ → ℕ) (j : ℕ) : ℚ :=
  (digit F false j:ℚ) - (digit F true j:ℚ)

theorem diffLe (F : Bool → ℕ → ℕ) (j : ℕ) : diffAt F j ≤ valueAt F j := by
  unfold diffAt valueAt
  by_cases h : digit F true j ≤ digit F false j
  · rw [Nat.cast_sub h]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,sub_nonpos]
  exact_mod_cast le_of_not_ge h

theorem alwaysSeries (hb : 2≤b.val) (hc : c<4) (i : Bool)
    {k e l : ℕ} (h : k+e+l ≤ N) :
    splitSeries N b c u k i (fun j => if j then l else e)
      (fun flag j => diffAt (pair b c k e l i flag) j.val / denominator b.val (k+e+l)) := by
  intro flag t
  let p := fun j : Bool => if j then l else e
  let F := pair b c k e l i flag
  have eq (q : Bool) : unsigned b c u k i p flag q = F q := by
    funext R
    exact sumBits b c u k p R i flag q hb hc
  have part (q : Bool) :
      (unsigned b c u k i p flag q t.val:ℚ) =
        ∑ s : Fin (N+1), (digit F q s.val:ℚ)*(t.val:ℚ)^s.val := by
    have hp := (unsignedDegree b c u k i p flag q).weaken h
    rw [eq] at hp ⊢
    have z : F q 1 < size F := by unfold size;cases q <;> omega
    rw [hp.read z,←Fin.sum_univ_eq_sum_range]
    rfl
  rw [panelPartialEq,unsignedDiff,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
    part false,part true,←sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro j _
  rw [←sub_mul,div_mul_eq_mul_div]
  rfl

theorem invoiceLe {k : ℕ} {i : Bool} (J : TailTable) (D : ℕ)
    (hb : 2≤b.val) (hc : c<4)
    (e l : ℕ) (hl : k+e+l ≤ N) :
    quoteEnd (canonical N (bill J D)) b c u k i e l ≤
    (contracted J (library N b c k i) k e l:ℚ)/denominator b.val (k+e+l)/D := by
  have eq := splitPrice (fun o a s => (J o a s : ℚ)/D) b c u k i
    (fun j => if j then l else e) _ (alwaysSeries (u:=u) hb hc i hl) hl
  rw [quoteEnd,readScan,bill,eq]
  apply max_le (by positivity)
  simp only [contracted,Nat.cast_sum,Nat.cast_mul,sum_div,Bool.false_eq_true,↓reduceIte]
  refine sum_le_sum fun o _ => sum_le_sum fun s _ => ?_
  refine le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (diffLe _ _) (by positivity)) (by positivity)) ?_
  unfold library
  exact le_of_eq (by ring)

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open Packed
variable {N : ℕ}

theorem branchLe {k : ℕ} {i : Bool} (J : TailTable) (D : ℕ)
    (hn : n ≤ N) (hb : 2≤b.val) (hc : c<4) (L : List Pair)
    (hd : 0 < den u b.val) (hL : k+L.length ≤ n) :
    schedule (L.map (fraction (den u b.val)))
      (quoteEnd (canonical N (bill J D)) b c u k i) 0 0 ≤
    (Packed.branch u b.val n k L (contracted J (library N b c k i) k):ℚ)/
      Packed.scale u b.val n D := by
  let xs := L.map (fraction (den u b.val))
  let F := quoteEnd (canonical N (bill J D)) b c u k i
  let G := fun e l => (contracted J (library N b c k i) k e l : ℚ) /
    denominator b.val (k+e+l) / D
  have safe : Safe xs := by
    intro x hx
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    unfold Packed.fraction
    exact ⟨by dsimp;positivity,by dsimp;positivity⟩
  have agree (e l : ℕ) (ha : e+l ≤ xs.length+0+0) : max (F e l) (G e l) = G e l := by
    simp only [xs,List.length_map] at ha
    exact max_eq_right (invoiceLe J D hb hc e l (by omega))
  refine le_trans (runMono safe (F:=F) (G:=fun e l => max (F e l) (G e l))
    (fun _ _ => le_max_left ..) (fun _ _ => le_max_left ..) 0 0) ?_
  rw [sameSchedule xs _ G 0 0 agree]
  exact (Packed.branchEq _ _ _ _ _ _ _ _ hd hL (fun _ _ _ => rfl)).le

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open Packed
variable {N : ℕ}

variable  {V : (Fin n → Status) → ℚ}
    {J : Window → TailTable} {F : ℕ → ℕ → TailTable} {D : ℕ}

theorem upperPage (hu : Width u) (hn : n ≤ N) (hb : 2 ≤ b.val) (hc : c<4)
    (ok : ∀ w : Window, w.k+w.x+w.y+w.z ≤ n → Dominates b u w V (bill (J w) D))
    (F : ℕ → ℕ → TailTable) (i j : Bool) (h : Tracks b.val g w) :
    Native.last b c u V i j g ≤
      decode (Packed.scale u b.val n D) (page b n u (library N b c) J F).detailed i j w := by
  have hw := h.size
  rw [Fintype.card_fin] at hw
  have hd := Packed.denPos hu b.val
  have len := fineSize u b.val n w hw
  rw [←detailEq u b.val n w hd,List.length_map] at len
  refine (Wide.finePrice hu (canonical N _) hn h (ok w hw) c i j).trans ?_
  rw [←detailEq u b.val n w hd]
  exact branchLe (J w) D hn hb hc _ hd (by omega)

theorem upperPool (hu : Width u) (hn : n ≤ N) (hb : 2 ≤ b.val) (hc : c<4)
    (ok : ∀ w : Window, ∀ r, w.x+w.y+w.z ≤ r → w.k+r ≤ n →
      Dominates b u w V (bill (F w.k r) D))
    (J : Window → TailTable) :
    Coarse.Controls n b.val (Native.last b c u V)
      (unpackPool (Packed.scale u b.val n D) (page b n u (library N b c) J F).pooled) := by
  intro i j g w r h lo hi
  have hw := h.size
  rw [Fintype.card_fin] at hw
  have hd := Packed.denPos hu b.val
  have len := coarseSize u b.val w.k r n (by omega)
  rw [←Packed.poolEq u b.val n w.k r hd,List.length_map] at len
  refine (Wide.coarsePrice hu (canonical N _) hn h (ok w r lo (by omega)) c i j r lo hi).trans ?_
  rw [←Packed.poolEq u b.val n w.k r hd]
  exact branchLe (F w.k r) D hn hb hc _ hd (by omega)

end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
