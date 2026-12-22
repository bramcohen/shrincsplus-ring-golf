import Uniform2753PacketFold
import Uniform2754ChainOrderedProofNativeTally
import Uniform2754ChainOrderedProofNativeDominates
import Uniform2754ChainPrefixProofLastUpper

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 10000

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

variable {n u : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window} {m : Mask} {l : Labeling m (Fin n)}

namespace PacketCounts
variable {v : Window} {y : Fin n → Census.Group}

def hits (s : ℕ) := if s=0 then 0 else 1
def hot (w v : Window) := hits v.tx + hits v.ty + hits w.ty
def firstFour (j : ℕ) (w v : Window) := hot w v + if j=32 then hits w.tz else 0
def recent (w v : Window) := v.k+v.x+v.y+v.z+w.z

theorem hotCount (d : Counts w v y) (t : Finset (Fin n)) (l : ℕ)
    (premium : ∀ i ∈ t, (y i).1 < l ∧ (y i).2 ≠ 1) :
    t.card ≤ ∑ a ∈ range l,
      hits (if a=0 then v.tx else if a=1 then v.ty else if a=2 then w.ty else w.tz) := by
  let age := fun i => (y i).1
  let flag := fun a : ℕ => if a=0 then v.tx else if a=1 then v.ty else if a=2 then w.ty else w.tz
  have inj : Set.InjOn age ↑t := fun i hi j hj e =>
    d.unique i j e (premium i hi).2 (premium j hj).2
  rw [←card_image_of_injOn inj]
  have sub : t.image age ⊆ range l := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (premium i hi).1
  refine le_trans (b := ∑ a ∈ t.image age, hits (flag a)) ?_
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
  have e : ∀ a ∈ t.image age, hits (flag a) = 1 := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have fee : (y i).2 ≤ budget (flag (age i)) := d.fees i
    have k := (d.kind i).2
    have ex := (premium i hi).2
    unfold hits
    split
    · rename_i h
      rw [h] at fee
      simp [budget] at fee
      omega
    rfl
  exact le_of_eq (by rw [sum_congr rfl e]; simp)

theorem recentCount (d : Counts w v y) (t : Finset (Fin n))
    (kind : ∀ i ∈ t, (y i).1 ≠ 4) : t.card ≤ recent w v := by
  have all : ∑ a ∈ range 6, countAt y a = n := by
    have h : ∀ i ∈ (univ : Finset (Fin n)), (y i).1 ∈ range 6 :=
      fun i _ => mem_range.mpr (Nat.lt_succ_of_le (d.kind i).1)
    simpa [countAt] using sum_fiberwise_of_maps_to (g:=fun i => (y i).1) h (fun _ => (1:ℕ))
  have sub : t ⊆ univ \ (univ.filter fun i => (y i).1 = 4) := by
    intro i hi
    simp [kind i hi]
  have tot : t.card ≤ n - countAt y 4 := by
    simpa [card_sdiff_of_subset (subset_univ _), countAt] using card_le_card sub
  simp only [sum_range_succ,sum_range_zero,zero_add] at all
  unfold recent
  have := d.z
  have := d.old
  rw [d.center,d.x,d.yCount] at all
  omega
#print axioms hotCount
#print axioms recentCount
end PacketCounts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 10000

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

variable {n u : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window} {m : Mask} {l : Labeling m (Fin n)}

namespace PacketCounts
variable {v : Window} {y : Fin n → Census.Group}
theorem firstThree (d : Counts w v y) (t : Finset (Fin n))
    (p : ∀ i ∈ t, (y i).1 < 3 ∧ (y i).2 ≠ 1) :
    t.card ≤ hot w v := by
  simpa [hot,sum_range_succ] using hotCount d t 3 p

theorem firstThreeOrFour (d : Counts w v y) (j : ℕ) (t : Finset (Fin n))
    (p : ∀ i ∈ t, ((y i).1 < 3 ∨ (j=32 ∧ (y i).1=3)) ∧ (y i).2 ≠ 1) :
    t.card ≤ firstFour j w v := by
  by_cases h : j=32
  · have e := hotCount d t 4 (by
      intro i hi
      obtain ⟨a,b⟩ := p i hi
      exact ⟨by omega,b⟩)
    simpa [firstFour,h,hot,sum_range_succ] using e
  simp only [firstFour,h,if_false,add_zero]
  apply firstThree d
  intro i hi
  simpa [h] using p i hi

def cap8 (w v : Window) (n : ℕ) := min (min n (recent w v)) (hot w v)
def cap4 (j : ℕ) (w v : Window) (n : ℕ) := min (min n (recent w v)) (firstFour j w v)
def cap2 (w v : Window) (n : ℕ) := min n (recent w v)

theorem buckets (d : Counts w v y) (j : ℕ) (R : Fin n → ℕ)
    (eight : ∀ i, 8 ≤ R i → (y i).1 < 3 ∧ (y i).2 ≠ 1)
    (four : ∀ i, 4 ≤ R i → ((y i).1 < 3 ∨ (j=32 ∧ (y i).1=3)) ∧ (y i).2 ≠ 1)
    (two : ∀ i, 2 ≤ R i → (y i).1 ≠ 4) :
    (univ.filter fun i => 8 ≤ R i).card ≤ cap8 w v n ∧
    (univ.filter fun i => 4 ≤ R i).card ≤ cap4 j w v n ∧
    (univ.filter fun i => 2 ≤ R i).card ≤ cap2 w v n := by
  have r (a : ℕ) (ha : 2 ≤ a) : (univ.filter fun i => a ≤ R i).card ≤ cap2 w v n := by
    refine le_min (by simpa using (card_le_univ (univ.filter fun i => a ≤ R i))) ?_
    exact recentCount d _ fun i hi => two i (ha.trans (mem_filter.mp hi).2)
  exact ⟨le_min (r 8 (by decide)) (firstThree d _ fun i hi => eight i (mem_filter.mp hi).2),
    le_min (r 4 (by decide)) (firstThreeOrFour d j _ fun i hi => four i (mem_filter.mp hi).2),
    r 2 le_rfl⟩
#print axioms buckets
end PacketCounts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending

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
namespace PacketCounts

/-- A tariff indexed by the three cumulative counts, in decreasing rate order. -/
def Majorant (n : ℕ) (b : Fin 11) (k : Fin 3) (j r : ℕ)
    (rate : Census.Group → ℕ) (price : ℕ → ℕ → ℕ → ℚ) :=
  ∀ (f : Fin n → Status) (h m a : ℕ), h ≤ m → m ≤ a → a ≤ n →
    let tag := Census.grouped b.val false
    (univ.filter fun i => 8 ≤ rate (tag (f i))).card ≤ h →
    (univ.filter fun i => 4 ≤ rate (tag (f i))).card ≤ m →
    (univ.filter fun i => 2 ≤ rate (tag (f i))).card ≤ a →
    Census.packetQuote k j tag f r ≤ price h m a

theorem profileDominates (j r : ℕ) {v : ℚ} (hv : 0 ≤ v)
    (rate : Census.Group → ℕ) (price : ℕ → ℕ → ℕ → ℚ)
    (eight : ∀ y, 8 ≤ rate y → y.1 < 3 ∧ y.2 ≠ 1)
    (four : ∀ y, 4 ≤ rate y → (y.1 < 3 ∨ (j=32 ∧ y.1=3)) ∧ y.2 ≠ 1)
    (two : ∀ y, 2 ≤ rate y → y.1 ≠ 4)
    (major : Majorant n b k j r rate price)
    (upper : ∀ m a s, let z := Single.projectedWindow w n a s m
      v * price (cap8 w z n) (cap4 j w z n) (cap2 w z n) ≤ Y m a s) :
    Dominates (n:=n) b u w
      (fun f => v * Census.packetQuote k j (Census.grouped b.val false) f r) Y := by
  intro g h f m l x pos
  let t := Single.updated b.val g (picked x)
  let y := Census.grouped b.val false ∘ t
  have e := buckets (tally h x pos) j (rate ∘ y) (fun i => eight _) (fun i => four _) (fun i => two _)
  refine le_trans (mul_le_mul_of_nonneg_left (major t _ _ _ ?_ ?_ ?_ e.1 e.2.1 e.2.2) hv)
    (upper m (engaged (picked x)).card (stays (picked x)))
  · exact min_le_min le_rfl (Nat.le_add_right _ _)
  · exact min_le_left _ _
  · exact min_le_left _ _
#print axioms profileDominates
end PacketCounts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending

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
namespace PacketCounts

open Packed
abbrev Prices := ℕ → ℕ → ℕ → ℕ

def finePage (n j : ℕ) (T : Prices) (w : Window) : TailTable := fun o a s =>
  let recent := min n (s+(a-s)+w.x+min w.y (n-w.x-a)+w.z)
  let premium := (if o then 1 else 0) + hits w.tx + hits w.ty
  T (min recent premium) (min recent (premium + if j=32 then hits w.tz else 0)) recent

def poolPage (n j : ℕ) (T : Prices) (_k z : ℕ) : TailTable := fun o a s =>
  let recent := min n (s+(a-s)+z)
  let premium := (if o then 1 else 0) + 2
  T (min recent premium) (min recent (premium + if j=32 then 1 else 0)) recent

theorem fineEq (j D : ℕ) (T : Prices) (w : Window) (m : Mask) (a s : ℕ) :
    let z := Single.projectedWindow w n a s m
    bill (finePage n j T w) D m a s =
      (T (cap8 w z n) (cap4 j w z n) (cap2 w z n) : ℚ) / D := by
  by_cases hm : m.Nonempty <;>
    simp [bill,flagged,finePage,cap8,cap4,cap2,recent,firstFour,hot,Single.projectedWindow,
      ← Finset.nonempty_iff_ne_empty,hm,hits]

def IsMonotone (T : Prices) (n : ℕ) :=
  ∀ a b c d e f, a ≤ d → b ≤ e → c ≤ f → d ≤ e → e ≤ f → f ≤ n → T a b c ≤ T d e f

theorem poolLe (j D : ℕ) (T : Prices) (mono : IsMonotone T n) (w : Window) (z : ℕ)
    (hz : w.x+w.y+w.z ≤ z) (m : Mask) (a s : ℕ) :
    let v := Single.projectedWindow w n a s m
    (T (cap8 w v n) (cap4 j w v n) (cap2 w v n) : ℚ) / D ≤
      bill (poolPage n j T w.k z) D m a s := by
  intro v
  let o := decide (m ≠ ∅)
  let p := (if o then 1 else 0) + 2
  have one (x : ℕ) : hits x ≤ 1 := by unfold hits; split <;> decide
  have eq : hits v.tx = (if o then 1 else 0) := by
    by_cases hm : m.Nonempty <;>
      simp [v,Single.projectedWindow,hits,o,← Finset.nonempty_iff_ne_empty,hm]
  have hp : hot w v ≤ p := by
    unfold hot
    rw [eq]
    unfold p
    have := one v.ty
    have := one w.ty
    omega
  have hr : recent w v ≤ s+(a-s)+z := by
    simp only [v,Single.projectedWindow,recent]
    omega
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply mono
  · exact min_le_min (min_le_min le_rfl hr) hp
  · exact min_le_min (min_le_min le_rfl hr) (Nat.add_le_add hp (by
      by_cases hj : j=32 <;> simp [hj,one]))
  · exact min_le_min le_rfl hr
  · exact min_le_min le_rfl (Nat.le_add_right _ _)
  · exact min_le_left _ _
  · exact min_le_left _ _
#print axioms fineEq
#print axioms poolLe
end PacketCounts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
