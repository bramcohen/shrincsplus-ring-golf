import Uniform2753ProfilePage
import Uniform2753IntegerQuote
import Uniform2753ProfileStart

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

/-- The list contains integer prices, already normalized to the common grid. -/
def priceMax (xs : List ℕ) : ℕ :=
  xs.foldr max 0

theorem price_le {a : ℕ} {xs : List ℕ} (ha : a ∈ xs) : a ≤ priceMax xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ≤ max x (priceMax xs)
    rcases List.mem_cons.mp ha with e | h
    · exact e ▸ le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

def jointTable (n : ℕ) (P : ℕ → Prices) : Prices :=
  fun a b c => priceMax ((List.range (n+1)).map fun i => P i a b c)

theorem jointLe {d : ℕ} (hd : d ≤ n) (P : ℕ → Prices) (a b c : ℕ) :
    P d a b c ≤ jointTable n P a b c := by
  apply price_le
  exact List.mem_map.mpr ⟨d,List.mem_range.mpr (by omega),rfl⟩

theorem jointMono (P : ℕ → Prices) (hm : ∀ d ≤ n, IsMonotone (P d) n) :
    IsMonotone (jointTable n P) n := by
  intro a b c x y z ha hb hc hxy hyz hzn
  suffices ∀ l : List ℕ, (∀ i ∈ l, i ≤ n) →
      priceMax (l.map fun i => P i a b c) ≤ jointTable n P x y z by
    exact this _ (fun i hi => Nat.le_of_lt_succ (List.mem_range.mp hi))
  intro l
  induction l with
  | nil => exact fun _ => Nat.zero_le _
  | cons i l ih =>
    intro ok
    have hi := ok i (by simp)
    exact max_le ((hm i hi a b c x y z ha hb hc hxy hyz hzn).trans (jointLe hi P x y z))
      (ih (fun j hj => ok j (List.mem_cons_of_mem _ hj)))

theorem jointMajor {j r D : ℕ} {v : ℚ} (hv : 0 ≤ v) (hr : r ≤ n)
    (P : ℕ → Prices) (rate : Census.Group → ℕ)
    (h : Majorant n b k j r rate (fun x y z => (P r x y z : ℚ) / D / v)) :
    Majorant n b k j r rate (fun x y z => (jointTable n P x y z : ℚ) / D / v) := by
  intro f a c d hac hcd hdn tag ha hc hd
  exact (h f a c d hac hcd hdn ha hc hd).trans
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (jointLe hr P a c d)) (Nat.cast_nonneg _)) hv)
#print axioms jointMajor
#print axioms jointMono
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
open Mixed.Combine
open Census.PolynomialPrice

def eachPrice (n D : ℕ) (v : ℕ → ℕ) (d : ℕ) : Prices :=
  fun a b c => readRow (quoteTicks n D v (rates n a b c)) d

def integerPage (n D : ℕ) (v : ℕ → ℕ) : Prices :=
  fun a b c => priceMax (quoteTicks n D v (rates n a b c))

theorem jointEq (n D : ℕ) (v : ℕ → ℕ) :
    integerPage n D v = jointTable n (eachPrice n D v) := by
  funext a b c
  unfold integerPage jointTable eachPrice
  congr 1
  have tab (p : ℕ → ℕ) : Census.PolynomialPrice.row n p =
      (List.range (n+1)).map (fun i => readRow (Census.PolynomialPrice.row n p) i) := by
    unfold Census.PolynomialPrice.row
    apply List.map_congr_left
    intro d hd
    exact (readEq (Nat.le_of_lt_succ (List.mem_range.mp hd)) p).symm
  exact tab (fun d => tick (v d) D (readRow (Census.PolynomialPrice.rows n (rates n a b c)) d) d)

theorem intMono (n D : ℕ) (v : ℕ → ℕ) : IsMonotone (integerPage n D v) n := by
  rw [jointEq]
  apply jointMono
  intro d hd a b c x y z ha hb hc _ _ _
  simp only [eachPrice,quoteTicks,readEq hd,rowsEq hd]
  exact monoTick n (v d) D d ha hb hc

def coefficientPrice (n d : ℕ) (a b c : ℕ) :=
  2 * coefficients ((rates n a b c : Multiset ℕ).map fun (i : ℕ) => (i:ℚ)/2048) d

theorem intMajor {j r D : ℕ} {v : ℕ → ℕ} (hv : 0 < v r) (hD : 0 < D) (hr : r ≤ n)
    (rate : Census.Group → ℕ)
    (h : Majorant n b k j r rate (coefficientPrice n r)) :
    Majorant n b k j r rate (fun x y z => (integerPage n D v x y z : ℚ) / D / v r) := by
  rw [jointEq]
  apply jointMajor (Nat.cast_nonneg _) hr
  intro f a c d hac hcd hdn tag ha hc hd
  exact (h f a c d hac hcd hdn ha hc hd).trans
    (quoteTicksUpper v hr hv hD (rates n a c d))
#print axioms intMajor
#print axioms intMono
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
open Mixed.Combine
open Reentry.Uniform2754.HighSource.LateCount.Full
open Census.PolynomialPrice
def bucketRate (v : Census.Group → ℕ) (y : Census.Group) :=
  if 4 < v y then 8 else if 2 < v y then 4 else if 1 < v y then 2 else 1

def GroupBound (k : Fin 3) (b : Fin 11) (n j : ℕ) (v : Census.Group → ℕ) :=
  ∀ (f : Fin n → Status) (p : Profile),
    let tag := Census.grouped b.val false
    (univ.filter fun i => 4 < v (tag (f i))).card ≤ p.high →
    (univ.filter fun i => 2 < v (tag (f i))).card ≤ p.high+p.mid →
    (univ.filter fun i => 1 < v (tag (f i))).card ≤ p.recent →
    ∀ r, Census.packetQuote k j tag f r ≤ 2 * p.quote k n j r

theorem groupMajor {j : ℕ} (lo : 32 ≤ j) (hi : j < 40) (r : ℕ) (v : Census.Group → ℕ)
    (h : GroupBound k b n j v) :
    Majorant n b k j r (bucketRate v) (coefficientPrice n r) := by
  intro f a m c ham hmc hcn tag ha hm hc
  let p : Profile := ⟨c,a,m-a⟩
  have eq : p.high+p.mid=m := Nat.add_sub_of_le ham
  have eight (y : Census.Group) : 8 ≤ bucketRate v y ↔ 4 < v y := by
    unfold bucketRate; split_ifs <;> omega
  have four (y : Census.Group) : 4 ≤ bucketRate v y ↔ 2 < v y := by
    unfold bucketRate; split_ifs <;> omega
  have two (y : Census.Group) : 2 ≤ bucketRate v y ↔ 1 < v y := by
    unfold bucketRate; split_ifs <;> omega
  simp only [eight] at ha
  simp only [four] at hm
  simp only [two] at hc
  have step := h f p ha (eq.symm ▸ hm) hc r
  rw [profileQuote p k lo hi,eq] at step
  exact step
#print axioms groupMajor
end PacketCounts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
