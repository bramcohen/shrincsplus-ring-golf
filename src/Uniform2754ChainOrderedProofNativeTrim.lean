import Uniform2754ChainOrderedProofNativeWidth
import Uniform2754ChainOrderedProofNativeInvoices
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census


open Reentry.Partial Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Alias29
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Cover


def leftCap (N l r : ℤ) : ℤ :=
  (N-r+1)/2 + if r%2=0 ∧ r<N ∧ (r=0 ∨ l+1<r) then 1 else 0

private theorem decCap {N l r z : ℤ} (ev : N%2=0) (hl : l<r) (h : 0≤r)
    (hz : r<z) (ub : z≤N)
    (gap : 0<r → r%2=0 → l+1=r → z=N ∨ r+4≤z) :
    leftCap N r z + 1 ≤ leftCap N l r := by
  have extra : r=0 ∨ r%2≠0 ∨ l+1<r ∨ z=N ∨ r+4≤z := by
    by_cases a : r=0
    · exact Or.inl a
    by_cases b : r%2=0
    · by_cases c : l+1=r
      · exact Or.inr (Or.inr (Or.inr (gap (by omega) b c)))
      omega
    omega
  unfold leftCap
  split_ifs <;> omega

theorem legalDrop {h i : ℕ} {l r : ℤ} (ev : size h % 2=0) (hr : 0≤r)
    (e : Cover.legal h l r i) :
    leftCap (size h) r (R h i (tile h r i).2) + 1 ≤ leftCap (size h) l r := by
  let x := (tile h r i).2
  let d := size (h-i-1)
  obtain ⟨low,mid,hi⟩ := e
  apply decCap ev (low.trans_le mid) hr hi (min_le_left ..)
  intro pos par step
  have eq : (2*x-1)*d=r := by
    change l < max 0 ((2*x-1)*d) at low
    change max 0 ((2*x-1)*d) ≤ r at mid
    omega
  change min (size h) ((2*x+1)*d)=size h ∨ r+4 ≤ min (size h) ((2*x+1)*d)
  have dp : 1≤d := size_pos _
  have two : 2≤d := by
    by_contra hn
    rw [show d=1 by omega,mul_one] at eq
    omega
  have id : (2*x+1)*d=(2*x-1)*d+2*d := by ring
  omega

theorem routeCap {h q n : ℕ} {l r : ℤ} {g : List Tile} (ev : size h % 2=0)
    (hr : 0≤r) (m : g ∈ routes h q n l r) :
    (n:ℤ) ≤ leftCap (size h) l r := by
  induction n generalizing l r g with
  | zero =>
    rw [routes] at m
    split at m
    · rename_i h
      unfold leftCap
      split <;> omega
    simp at m
  | succ n ih =>
    rw [routes] at m
    obtain ⟨i,_,m⟩ := List.mem_flatMap.mp m
    split at m
    · rename_i leg
      obtain ⟨ys,hy,_⟩ := List.mem_map.mp m
      have hi := ih (hr.trans leg.2.2.le) hy
      have dx := legalDrop ev hr leg
      omega
    simp at m

theorem countLimit {h d : ℕ} {g : List Tile} (hp : 0<h) (e : g ∈ templates h d) :
    d ≤ 2^(h-1)+1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have ev : size (a+1)%2=0 := by rw [size_succ];omega
  have hi := routeCap ev (show (0:ℤ)≤0 by decide) (List.mem_toFinset.mp e)
  rw [size_succ] at hi
  have pos := size_pos a
  have eq : size a = ((2^a:ℕ):ℤ) := by simp [size]
  unfold leftCap at hi
  rw [Nat.succ_sub_one]
  split at hi <;> omega

def maxDegree (p : Fin 44) := 2^(span p.val-1)+1

theorem noTerm (p : Fin 44) (d a b : ℕ) (miss : maxDegree p < d) :
    coefficient p d a b = 0 := by
  have nil : templates (span p.val) d = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro g e
    exact (Nat.not_le.mpr miss) (countLimit (by unfold span;omega) e)
  simp [coefficient,nil]

theorem cut4 (p : Fin 44) (d a b : ℕ) (late : 40≤p.val) (over4 : 4<a+b) :
    coefficient p d a b=0 := by
  unfold coefficient
  dsimp only
  rw [if_neg (by omega),if_neg (by omega)]
  apply Finset.sum_eq_zero
  intro g _
  simp [Close.ending,Fourth.carried,Close.countPay,show ¬a+b≤4 by omega,
    show ¬a+1+b≤4 by omega]

theorem zeroLine {B : Multiset Rates} {F : ℕ → ℕ → ℚ} (h : ∀ c r,F c r=0)
    (d a b : ℕ) : evaluate B F d a b = 0 := by
  induction B using Multiset.induction_on generalizing d a b with
  | empty => simp [evaluate,h]
  | cons v B ih =>
    have q : evaluate (v ::ₘ B) F = addEntry v (evaluate B F) := by simp [evaluate]
    rw [q]
    simp [addEntry,ih]

theorem trimBill {n : ℕ} (p : Fin 44) (k : Fin 3) (tag : Paired.Status → Group)
    (g : Fin n → Paired.Status) (late : 40≤p.val) :
    totalBill k p tag g = ∑ m ∈ Icc 3 (min (maxDegree p) n), quotation k p 44 m tag g := by
  rw [totalBill,if_neg (by omega),lastBill]
  symm
  apply sum_subset
  · intro i hi; simp at hi ⊢;omega
  intro i hi ne
  have q : maxDegree p < i := by simp at hi ne;omega
  unfold quotation amount line
  exact zeroLine (noTerm p i · · q) _ _ _
#print axioms trimBill
#print axioms countLimit
#print axioms noTerm
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 10000

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered 

variable {n u : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window} {m : Mask} {l : Labeling m (Fin n)}



variable {k : Fin 3} {p : Fin 44} {Y : Pay}



def coarseCount (n r a t : ℕ) := min (n-t) (a-t+r)

theorem fallback {U B r : ℕ} (u0 : 0<U) (b0 : 0<B)
    (lo : 32≤p.val) (upper : w.x+w.y+w.z≤r)
    (e : ∀ m a t, t≤n →
      (topBill n U B 0 p b t (coarseCount n r a t) : ℚ) ≤ ↑(B*U^n)*Y m a t) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.coarse b.val)) Y := by
  rw [Census.sharedBill p lo k n]
  apply natCollapsed u0 b0
  intro m a t h v small cap
  have ht : t+h≤n := cap
  have hr : h≤coarseCount n r a t := by
    change h ≤ a-t+w.x+min w.y (n-w.x-a)+w.z at small
    unfold coarseCount
    omega
  have cp : t+coarseCount n r a t≤n := by unfold coarseCount;omega
  refine ⟨stripe n t h,stripeEq ..,?_⟩
  rw [stripeLength ht]
  exact (Nat.cast_le.mpr (topBillLE hr cp)).trans (e m a t (by omega))

def minimum (k : Fin 3) (p : Fin 44) (b : Fin 11) (merge : Bool) (g : Fin n → Status) :=
  min (Census.totalBill k p (Census.grouped b.val merge) g)
    (Census.totalBill k p (Census.coarse b.val) g)

theorem minimumLeft {merge : Bool} (lo : 32≤p.val)
    (e : Dominates (n:=n) b u w (Census.totalBill 0 p (Census.grouped b.val merge)) Y) :
    Dominates (n:=n) b u w (minimum k p b merge) Y := by
  intro g h f m l x t
  unfold minimum
  rw [Census.sharedBill p lo k n]
  exact (min_le_left ..).trans (e g h f m l x t)

theorem minimumRight {merge : Bool}
    (e : Dominates (n:=n) b u w (Census.totalBill k p (Census.coarse b.val)) Y) :
    Dominates (n:=n) b u w (minimum k p b merge) Y := by
  intro g h f m l x t
  exact (min_le_right ..).trans (e g h f m l x t)
#print axioms fallback
#print axioms minimumLeft
#print axioms minimumRight
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
