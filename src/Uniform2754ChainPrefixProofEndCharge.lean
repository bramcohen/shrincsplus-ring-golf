import Uniform2754ChainPrefixProofIdle
import Uniform2754ChainPrefixProofEndPrice
import Uniform2754ChainRepairGapClipGrow
import Uniform2754ChainPrefixProofSplitPrice
import Uniform2754ChainPrefixProofRealize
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


variable {Y : Pay} {V : (Fin n → Status) → ℚ}

variable {N : ℕ}
namespace Wide
theorem expandMask (E : Expansion N Y) (hn : n ≤ N) (h : Tracks b.val g w)
    (c u : ℕ) (f : Bits 4) (d m : Mask) :
    (∑ l : Labeling m (Fin n), ∑ x : Choices g u b.val f (role l),
      maskFee b c u g (picked x) * digitCost b c d (picked x) *
        Y m (engaged (picked x)).card (stays (picked x))) =
    ∑ p : Pick (Fin n), weight g u b.val p *
      ∑ t, atPoint b c u w.k f d m (E.factor m t) (E.base t) (load p) N := by
  have eq (r : Fin n → Choice) : Y m (engaged r).card (stays r) =
      ∑ t, E.factor m t (activeChoices r).card * E.base t ^ stays r := by
    exact E.exactAt m _ _ ((card_le_univ _).trans (by simpa using hn))
      ((card_le_univ _).trans (by simpa using hn))
  simp_rw [eq,mul_sum]
  have tilt (V : ℕ → ℚ) (X : ℚ) (p : Bool → ℕ) :
      atPoint b c u w.k f d m V X p N = atPoint b c u w.k f d m V X p n :=
    (constantLoad ..).trans (constantLoad ..).symm
  simp_rw [tilt]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (p : Pick (Fin n)) (t : Fin (N+1)) =>
    weight g u b.val p * atPoint b c u w.k f d m (E.factor m t) (E.base t) (load p) n)]
  conv_lhs =>
    arg 2;ext l;rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [←h.k]
  exact powerMatrix b c u f d m (E.factor m t) (E.base t) h.reach.1

theorem readout (E : Expansion N Y) (hn : n ≤ N) (h : Tracks b.val g w)
    (c u : ℕ) (f : Bits 4) (e : Bool) :
    direct b c u f e g Y =
      ∑ p : Pick (Fin n), weight g u b.val p * interpolate E b c u w.k f e (load p) := by
  unfold direct interpolate
  simp_rw [expandMask E hn h c u f]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun d _ => ?_
  ring

theorem charge (E : Expansion N Y) (hn : n ≤ N) (h : Tracks b.val g w)
    (y : Dominates b u w V Y) (c : ℕ) (i j : Bool) :
    Native.last b c u V i j g ≤
      ∑ p : Pick (Fin n), weight g u b.val p * quoteEnd E b c u w.k i (load p false) (load p true) := by
  unfold Native.last
  refine le_trans (avgMono (fun x => (bound h y c i (stencil b.val x)).trans_eq
    (readout E hn h c u _ i))) ?_
  simp only [avgSeries,avgTimes]
  apply sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => rateNonneg ..)
  have eq : (fun d : Bool => if d then load p true else load p false) = load p := by
    funext d;cases d <;> rfl
  rw [quoteEnd,eq]
  exact le_max_right ..

theorem finePrice (hu : Width u) (E : Expansion N Y) (hn : n ≤ N) (h : Tracks b.val g w)
    (y : Dominates b u w V Y) (c : ℕ) (i j : Bool) :
    Native.last b c u V i j g ≤
      schedule (Fine.grid n u b.val w) (quoteEnd E b c u w.k i) 0 0 :=
  (charge E hn h y c i j).trans (Fine.blockPrice hu b.isLt h _ (fun _ _ => le_max_left ..))

theorem coarsePrice (hu : Width u) (E : Expansion N Y) (hn : n ≤ N) (h : Tracks b.val g w)
    (y : Dominates b u w V Y) (c : ℕ) (i j : Bool)
    (r : ℕ) (lo : w.x+w.y+w.z ≤ r) (hi : r ≤ n-w.k) :
    Native.last b c u V i j g ≤
      schedule (Coarse.grid n u b.val w.k r) (quoteEnd E b c u w.k i) 0 0 := by
  refine (charge E hn h y c i j).trans ?_
  rw [objective]
  exact Coarse.envelope hu b.isLt h r lo hi _ (fun _ _ => le_max_left ..) 0 0

end Wide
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


variable {N : ℕ}
abbrev RateTable (N : ℕ) := ℕ → ℕ → Bool → Fin (N+1) → ℕ
abbrev TailTable := Bool → ℕ → ℕ → ℕ

def bill (J : TailTable) (D : ℕ) : Pay :=
  flagged (fun o a s => (J o a s : ℚ)/D)

def contracted (J : TailTable) (A : RateTable N) (k e l : ℕ) :=
  ∑ o, ∑ t : Fin (N+1), A e l o t * J o (k+e+l) t.val

def Represents (N n : ℕ) (b : Fin 11) (c u k : ℕ) (i : Bool) (A : RateTable N) :=
  ∀ e l, k+e+l ≤ n → splitSeries N b c u k i (fun j => if j then l else e)
    (fun o t => (A e l o t : ℚ)/denominator b.val (k+e+l))

theorem invoiceEq {k : ℕ} {i : Bool} {A : RateTable N} (J : TailTable) (D : ℕ)
    (hn : n ≤ N) (cert : Represents N n b c u k i A)
    (e l : ℕ) (hl : k+e+l ≤ n) :
    quoteEnd (canonical N (bill J D)) b c u k i e l =
    (contracted J A k e l:ℚ)/denominator b.val (k+e+l)/D := by
  have eq := splitPrice (fun o a s => (J o a s : ℚ)/D) b c u k i
    (fun j => if j then l else e) _ (cert e l hl) (hl.trans hn)
  rw [quoteEnd,readScan,bill,eq]
  suffices ez : (∑ o, ∑ t : Fin (N+1),
        ((A e l o t:ℚ)/denominator b.val (k+e+l)) * ((J o (k+e+l) t.val:ℚ)/D)) =
        (contracted J A k e l:ℚ)/denominator b.val (k+e+l)/D by
    change max 0 _ = _
    simp only [Bool.false_eq_true,↓reduceIte,ez]
    exact max_eq_right (by positivity)
  simp only [contracted,Nat.cast_sum,Nat.cast_mul,sum_div]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

open Packed
theorem endCharge {k : ℕ} {i : Bool} {A : RateTable N} (J : TailTable) (D : ℕ)
    (hn : n ≤ N) (cert : Represents N n b c u k i A) (L : List Pair)
    (hd : 0 < den u b.val) (hL : k+L.length ≤ n) :
    schedule (L.map (fraction (den u b.val)))
      (quoteEnd (canonical N (bill J D)) b c u k i) 0 0 =
    (Packed.branch u b.val n k L (contracted J A k):ℚ)/Packed.scale u b.val n D :=
  Packed.branchEq _ _ _ _ _ _ _ _ hd hL (invoiceEq J D hn cert)

end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
