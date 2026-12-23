import Uniform2754LightFirstRecord
import Uniform2754LightInteriorRecord
import Uniform2754LightMarkedNestQ

/-! UNTESTED. On the support of the prefix, each nonempty age has
two possible tags. Add the wild count once per marked state before
the zero test. The same slices cover the first and interior records. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Reuse Reuse.Later
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

def prefixSlice (q k : ℕ) (v : Marked → ℕ) (ordinary : Window → ℕ) (wild : ℕ → ℕ) : Bool :=
  (List.range (q-k+1)).all fun x =>
  (List.range (q-k-x+1)).all fun y =>
  (List.range (q-k-x-y+1)).all fun z =>
  (List.range (min x 1+1)).all fun a =>
  (List.range (min y 1+1)).all fun b =>
  (List.range (min z 1+1)).all fun t =>
    decide (v ⟨⟨k,x,y,z⟩,a,b,t⟩ ≤ ordinary ⟨k,x,y,z,a,b,t⟩ + wild k)

def prefixAmount (q : ℕ) (ordinary : Window → ℕ) (wild : ℕ → ℕ) (fee : Window → ℕ) :=
  amountAt q fun k x y z a b t =>
    let w : Window := ⟨k,x,y,z,a,b,t⟩
    let n := ordinary w + wild k
    if n == 0 then 0 else n * fee w

theorem prefixAmount_bound (q : ℕ) (v : Marked → ℕ) (ordinary : Window → ℕ)
    (wild : ℕ → ℕ) (fee : Window → ℕ)
    (checks : ∀ k ≤ q, prefixSlice q k v ordinary wild = true) :
    ∑ s ∈ allMarked q, v s * fee (Paired.Duty.start s) ≤ prefixAmount q ordinary wild fee := by
  refine prefix_le_amountAt q v (fun k x y z a b t => ordinary ⟨k,x,y,z,a,b,t⟩ + wild k)
    (fun k x y z a b t => fee ⟨k,x,y,z,a,b,t⟩) ?_
  rintro ⟨⟨k,x,y,z⟩,a,b,t⟩ hs
  have ok := (memUniverse _ q).mp hs
  simp only [Sound, Counts.size] at ok
  have row := checks k (by omega)
  simp only [prefixSlice, List.all_eq_true, List.mem_range, decide_eq_true_eq] at row
  exact row x (by omega) y (by omega) z (by omega) a (by omega) b (by omega) t (by omega)

theorem firstNumerator_prefix (D : Books) (i : Fin 3) (q e t : ℕ) (L ordinary : Window → ℕ)
    (wild : ℕ → ℕ)
    (checks : ∀ k ≤ q, prefixSlice q k (Reuse.prescribed D (Event.width i) q e t 6) ordinary wild = true) :
    firstNumerator ((allMarked q).image Paired.Duty.start) (firstCount D i q e t) L ≤
      prefixAmount q ordinary wild L := by
  unfold firstNumerator
  have inj : Set.InjOn Paired.Duty.start ↑(allMarked q) := start_injective.injOn
  rw [sum_image inj]
  exact prefixAmount_bound q _ ordinary wild L checks

theorem interiorNumerator_prefix (u b q : ℕ) (p : Menu) (v : Marked → ℕ)
    (ordinary : Window → ℕ) (wild : ℕ → ℕ)
    (checks : ∀ k ≤ q, prefixSlice q k v ordinary wild = true) :
    interiorNumerator u b q p v ≤ prefixAmount q ordinary wild (recordPrice u b q p) :=
  prefixAmount_bound q v ordinary wild _ checks

#print axioms firstNumerator_prefix
#print axioms interiorNumerator_prefix

/-- Columns without a saved readiness proof can use the very same
upper counts as the ticket comparison. Only these upper counts enter the 192-bit size check. -/
theorem ready_of_prefix (D : Books) (cuts : Thresholds) (t : Fin 28)
    (ordinary : Fin 3 → Fin 6 → Window → ℕ) (wild : Fin 3 → Fin 6 → ℕ → ℕ)
    (checks : ∀ (i : Fin 3) (j : Fin 6), ∀ k ≤ t.val+1, prefixSlice (t.val+1) k
      (Reuse.prescribed D (Event.width i) (t.val+1) (cuts i t).1 (cuts i t).2 j.val)
        (ordinary i j) (wild i j) = true)
    (fits : ∀ i j, ∀ k ≤ t.val+1, fitsColumn (t.val+1)
      (fun r x y z a b c => ordinary i j ⟨r,x,y,z,a,b,c⟩ + wild i j r) k = true) :
    Reuse.ready D cuts t := by
  intro i j
  let v := Reuse.prescribed D (Event.width i) (t.val+1) (cuts i t).1 (cuts i t).2 j.val
  change Stored (t.val+1) v (encodeYoung (t.val+1) v)
  apply encodeStored
  rintro ⟨⟨k,x,y,w⟩,a,b,c⟩ hy z hz u hu
  have h := ((markedYoung _ _).mp hy).1
  simp only [Sound, Counts.size] at h
  simp only [ageLimit] at hz
  have row := checks i j k (by omega)
  have cap := fits i j k (by omega)
  simp only [prefixSlice, fitsColumn, List.all_eq_true, List.mem_range, decide_eq_true_eq] at row cap
  exact lt_of_le_of_lt
    (row x (by omega) y (by omega) z (by omega) a (by omega) b (by omega) u (by omega))
    (cap x (by omega) y (by omega) a (by omega) b (by omega) z (by omega) u (by omega))

#print axioms ready_of_prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
