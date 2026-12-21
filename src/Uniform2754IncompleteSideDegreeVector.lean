import Uniform2754IncompleteSideVectorBound
import Uniform2754IncompleteSideMixedTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward
open _root_.Uniform2754.SideEval.Wide

namespace Degrees

def evalAt (n : ℕ) (v f : ℕ → ℚ) (s : ℕ) :=
  ∑ i ∈ range (n+1), v i * f (s+i)

def prior (v : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | i+1 => v i

theorem shift (n : ℕ) (v f : ℕ → ℚ) (cut : ∀ d, n < d → f d = 0) (s : ℕ) :
    evalAt n v f (s+1) = evalAt n (prior v) f s := by
  unfold evalAt
  rw [sum_range_succ,sum_range_succ' (fun i => prior v i * f (s+i))]
  simp only [prior,cut (s+1+n) (by omega),mul_zero,zero_mul,add_zero]
  exact sum_congr rfl fun i _ => by rw [show s+1+i = s+(i+1) by omega]

theorem transition {n m : ℕ} {B : Spot → ℚ} {z : Spot} {v w f : ℕ → ℚ}
    (cut : ∀ d, n < d → f d = 0) (nn : ∀ d, 0 ≤ f d)
    (out : ∀ i ∈ range (n+1), 0 ≤ w i)
    (price : m ≤ z.1 → ∀ i ∈ range (n+1), prior v i + B z * v i ≤ w i) :
    degreeStep m B z (evalAt n v f) ≤ evalAt n w f := by
  intro s
  unfold degreeStep
  split
  · rename_i active
    rw [shift n v f cut s]
    unfold evalAt
    rw [mul_sum,←sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [←mul_assoc,←add_mul]
    exact mul_le_mul_of_nonneg_right (price active i hi) (nn _)
  exact sum_nonneg fun i hi => mul_nonneg (out i hi) (nn _)

structure Sweep (D : Cover.Band Spot) (addr : Spot → ℕ) (gap stop n m : ℕ)
    (B : Spot → ℚ) where
  lane : ℕ → Lane
  factor : ℕ → ℚ
  valid : ∀ i ∈ range (n+1), (lane i).Valid
  checked : ∀ i ∈ range (n+1), ((lane i).row 0).2.2 = true
  gaps : ∀ i ∈ range (n+1), (lane i).gap = gap
  stops : ∀ i ∈ range (n+1), (lane i).stop = stop
  nn : ∀ i ∈ range (n+1), 0 ≤ factor i
  seed : 1 ≤ ((lane 0).scale : ℚ) * factor 0
  price : ∀ r : ℕ, r < stop → ∀ z ∈ outgoing D (slotsHere 1 11) gap stop r, m ≤ z.1 →
    ∀ i ∈ range (n+1),
      prior (fun j => (component (lane j) (addr z) (r+gap+1) : ℚ) * factor j) i +
        B z * ((component (lane i) (addr z) (r+gap+1) : ℚ) * factor i) ≤
        ((lane i).output r (addr z) : ℚ) * factor i

variable {D : Cover.Band Spot} {addr : Spot → ℕ} {gap stop n m : ℕ}
  {B : Spot → ℚ} (S : Sweep D addr gap stop n m B)

def Sweep.project (f : ℕ → ℚ) (hf : ∀ d, 0 ≤ f d) : Projection ℕ ℕ gap stop where
  keys := range (n+1)
  lane := S.lane
  weight i s := S.factor i * f (s+i)
  valid := S.valid
  checked := S.checked
  gaps := S.gaps
  stops := S.stops
  nn i hi _s := mul_nonneg (S.nn i hi) (hf _)

theorem Sweep.terminal (f : ℕ → ℚ) (hf : ∀ d, 0 ≤ f d) :
    (S.project f hf).Terminal f := by
  intro s
  let P := S.project f hf
  have mem : 0 ∈ P.keys := mem_range.mpr (Nat.succ_pos _)
  refine le_trans ?_ (single_le_sum (f := fun i => ((P.lane i).scale : ℚ) * P.weight i s)
    (fun i hi => mul_nonneg (Nat.cast_nonneg _) (P.nn i hi s)) mem)
  change f s ≤ ((S.lane 0).scale : ℚ) * (S.factor 0 * f (s+0))
  rw [←mul_assoc,Nat.add_zero]
  exact le_mul_of_one_le_left (hf _) S.seed

theorem Sweep.table (ends : Endpoints D stop addr) (hb : ∀ z, 0 ≤ B z)
    (f : ℕ → ℚ) (hf : ∀ d, 0 ≤ f d) (cut : ∀ d, n < d → f d = 0) :
    StateTable D (slotsHere 1 11) gap stop (degreeStep m B) f ((S.project f hf).edge addr) := by
  refine (S.project f hf).table ends (S.terminal f hf) hf (degreeOrder m hb) ?_
  intro r hr z hz
  have t := transition (m := m) (B := B) (z := z) (n := n)
    (v := fun j => (component (S.lane j) (addr z) (r+gap+1) : ℚ) * S.factor j)
    (w := fun j => ((S.lane j).output r (addr z) : ℚ) * S.factor j)
    cut hf (fun i hi => mul_nonneg (Nat.cast_nonneg _) (S.nn i hi)) (S.price r hr z hz)
  unfold evalAt at t
  unfold Projection.value Projection.edge
  simpa only [project,Int.toNat_natCast,mul_assoc] using t

#print axioms Sweep.table
end Degrees

namespace FlagWeights

def extend (f : Flags → ℚ) (a i : Flags) : ℚ :=
  if Disjoint a i then f (a ∪ i) else 0

def carry (b : EdgeFlag) (v : Flags → ℚ) (i : Flags) :=
  if b ∈ i then v (i.erase b) else 0

def evalAt (S : Finset Flags) (v f : Flags → ℚ) (a : Flags) :=
  ∑ i ∈ S, v i * extend f a i

theorem extendNN {f : Flags → ℚ} (nn : ∀ i, 0 ≤ f i) (a i : Flags) :
    0 ≤ extend f a i := by
  unfold extend
  split
  · exact nn _
  exact le_rfl

theorem shift (S : Finset Flags) (v f : Flags → ℚ) (b : EdgeFlag)
    (closed : ∀ i ∈ S, insert b i ∈ S) (back : ∀ i ∈ S, i.erase b ∈ S)
    (a : Flags) (fresh : b ∉ a) :
    evalAt S v f (insert b a) = evalAt S (carry b v) f a := by
  unfold evalAt
  have left : (∑ i ∈ S, v i * extend f (insert b a) i) =
      ∑ i ∈ S.filter (fun i => b ∉ i), v i * extend f (insert b a) i := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro i hi h
    have mem : b ∈ i := by simpa [hi] using h
    simp [extend,mem]
  have right : (∑ i ∈ S, carry b v i * extend f a i) =
      ∑ i ∈ S.filter (fun i => b ∈ i), carry b v i * extend f a i := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro i hi h
    have mem : b ∉ i := by simpa [hi] using h
    simp [carry,mem]
  rw [left,right]
  refine sum_bij' (fun i _ => insert b i) (fun i _ => i.erase b) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨closed i (mem_filter.mp hi).1,mem_insert_self _ _⟩
  · intro i hi
    exact mem_filter.mpr ⟨back i (mem_filter.mp hi).1,notMem_erase _ _⟩
  · intro i hi
    exact erase_insert (mem_filter.mp hi).2
  · intro i hi
    exact insert_erase (mem_filter.mp hi).2
  intro i hi
  have miss := (mem_filter.mp hi).2
  simp [carry,extend,miss,fresh,insert_union,union_insert]

theorem transition {S : Finset Flags} {F G : Spot → ℚ} {z : Spot} {v w f : Flags → ℚ}
    (nn : ∀ i, 0 ≤ f i)
    (closed : G z ≠ 0 → ∀ i ∈ S, insert (edgeFlag z) i ∈ S)
    (back : G z ≠ 0 → ∀ i ∈ S, i.erase (edgeFlag z) ∈ S)
    (plain : ∀ i ∈ S, F z * v i ≤ w i)
    (price : ∀ i ∈ S, F z * v i + G z * carry (edgeFlag z) v i ≤ w i) :
    flagStep F G z (evalAt S v f) ≤ evalAt S w f := by
  intro a
  have le : F z * evalAt S v f a ≤ evalAt S w f a := by
    unfold evalAt
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (plain i hi) (extendNN nn _ _)
  unfold flagStep
  split
  · simpa using le
  rename_i fresh
  by_cases h : G z = 0
  · simpa only [h,zero_mul,add_zero] using le
  rw [shift S v f _ (closed h) (back h) a fresh]
  unfold evalAt
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [←mul_assoc,←mul_assoc,←add_mul]
  exact mul_le_mul_of_nonneg_right (price i hi) (extendNN nn _ _)

structure Sweep (D : Cover.Band Spot) (addr : Spot → ℕ) (gap stop : ℕ)
    (F G : Spot → ℚ) where
  keys : Finset Flags
  empty : ∅ ∈ keys
  lane : Flags → Lane
  factor : Flags → ℚ
  valid : ∀ i ∈ keys, (lane i).Valid
  checked : ∀ i ∈ keys, ((lane i).row 0).2.2 = true
  gaps : ∀ i ∈ keys, (lane i).gap = gap
  stops : ∀ i ∈ keys, (lane i).stop = stop
  nn : ∀ i ∈ keys, 0 ≤ factor i
  seed : 1 ≤ ((lane ∅).scale : ℚ) * factor ∅
  closed : ∀ r : ℕ, r < stop → ∀ z ∈ outgoing D (slotsHere 1 11) gap stop r,
    G z ≠ 0 → ∀ i ∈ keys, insert (edgeFlag z) i ∈ keys ∧ i.erase (edgeFlag z) ∈ keys
  price : ∀ r : ℕ, r < stop → ∀ z ∈ outgoing D (slotsHere 1 11) gap stop r,
    ∀ i ∈ keys, F z * ((component (lane i) (addr z) (r+gap+1) : ℚ) * factor i) +
      G z * carry (edgeFlag z)
        (fun j => (component (lane j) (addr z) (r+gap+1) : ℚ) * factor j) i ≤
        ((lane i).output r (addr z) : ℚ) * factor i

variable {D : Cover.Band Spot} {addr : Spot → ℕ} {gap stop : ℕ}
  {F G : Spot → ℚ} (S : Sweep D addr gap stop F G)

def Sweep.project (f : Flags → ℚ) (hf : ∀ d, 0 ≤ f d) : Projection Flags Flags gap stop where
  keys := S.keys
  lane := S.lane
  weight i s := S.factor i * extend f s i
  valid := S.valid
  checked := S.checked
  gaps := S.gaps
  stops := S.stops
  nn i hi _s := mul_nonneg (S.nn i hi) (extendNN hf _ _)

theorem Sweep.terminal (f : Flags → ℚ) (hf : ∀ d, 0 ≤ f d) :
    (S.project f hf).Terminal f := by
  intro s
  let P := S.project f hf
  refine le_trans ?_ (single_le_sum (f := fun i => ((P.lane i).scale : ℚ) * P.weight i s)
    (fun i hi => mul_nonneg (Nat.cast_nonneg _) (P.nn i hi s)) (show ∅ ∈ P.keys from S.empty))
  change f s ≤ ((S.lane ∅).scale : ℚ) * (S.factor ∅ * extend f s ∅)
  rw [←mul_assoc,show extend f s ∅ = f s by simp [extend]]
  exact le_mul_of_one_le_left (hf _) S.seed

theorem Sweep.table (ends : Endpoints D stop addr) (hF : ∀ z, 0 ≤ F z)
    (hG : ∀ z, 0 ≤ G z) (f : Flags → ℚ) (hf : ∀ d, 0 ≤ f d) :
    StateTable D (slotsHere 1 11) gap stop (flagStep F G) f ((S.project f hf).edge addr) := by
  refine (S.project f hf).table ends (S.terminal f hf) hf (flagOrder hF hG) ?_
  intro r hr z hz
  let v := fun j => (component (S.lane j) (addr z) (r+gap+1) : ℚ) * S.factor j
  let w := fun j => ((S.lane j).output r (addr z) : ℚ) * S.factor j
  have plain (i) (hi : i ∈ S.keys) : F z * v i ≤ w i := by
    by_cases h : G z = 0
    · simpa only [h,zero_mul,add_zero] using S.price r hr z hz i hi
    refine le_trans (le_add_of_nonneg_right (mul_nonneg (hG z) ?_)) (S.price r hr z hz i hi)
    unfold carry
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (S.nn _ (S.closed r hr z hz h i hi).2)
    exact le_rfl
  have t := transition (S := S.keys) (F := F) (G := G) (z := z) (v := v) (w := w)
    hf (fun h i hi => (S.closed r hr z hz h i hi).1)
    (fun h i hi => (S.closed r hr z hz h i hi).2) plain (S.price r hr z hz)
  unfold evalAt at t
  unfold Projection.value Projection.edge
  simpa only [project,Int.toNat_natCast,mul_assoc,v,w] using t

#print axioms Sweep.table
end FlagWeights
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
