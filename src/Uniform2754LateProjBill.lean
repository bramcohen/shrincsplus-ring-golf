import Uniform2754LateRowParts
import Uniform2754ChainLateProofMoment
import Uniform2754ChainLateProofClass
import Uniform2754ChainLateProofProfileMass
import Uniform2754ChainLateProofGrid
/-!
The projected Late bill as a computable expression (danieljperry-c1, CH38 bill table).

`projFits_of_census` leaves one numeric inequality per projected row:

  `Late.scale k i * ∑ m : Fin 9, (if Late.ordered j m then 0 else projectedBill (i+1) j (span j) m
     (LateCount.Full.total (grid (i+1)) (M j k i) k (i+1) j)) ≤ B.proj j k i`.

The left side is not kernel-reducible as written: `ordered`, `trim` and the `sizes` filter sit
under `open scoped Classical`, and `Profile.coeff` is the naive two-way recursion.  `bill_eq`
rewrites it into `billN`: the same sums with decidable conditions,
the mass read from a numerator table (`massOf`), the grid as three nested `range` sums, and
the coefficients as the integer row-by-row vector `cN` (one pass per row, `step`) over `2048^d` (`coeff_eq`), so that each
moment is one natural number `SN`.  Rows are checked by `decide +kernel` on `billN`.

No `sorry`.  No `native_decide`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
namespace ProjBill
open Finset Contacts Batch Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.LateCount (projectedBill sizes degree trim leafFactor shapeCount)
open Reentry.Uniform2754.HighSource.LateCount.Full (Profile grid)
open scoped Classical

/-- The rate of a profile in whole units (`Profile.rate` is this cast to `ℚ`). -/
def rateN (p : Profile) (i : ℕ) : ℕ :=
  if i < p.high then 8 else if i < p.high+p.mid then 4 else if i < p.recent then 2 else 1

theorem rate_eq (p : Profile) (i : ℕ) : p.rate i = (rateN p i : ℚ) := by
  unfold Profile.rate rateN; split_ifs <;> norm_num

/-- One row of the integer coefficient recursion in a single pass:
entry `e` of the result is `c[e] + (d+e) * r * c[e-1]` (with `prev` standing for `c[-1]`). -/
def step (r : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | d, prev, [] => [d*r*prev]
  | d, prev, x :: xs => (x + d*r*prev) :: step r (d+1) x xs

/-- The integer coefficient vector after `i` rows: entry `d` is `2048^d * p.coeff i d`. -/
def cN (p : Profile) : ℕ → List ℕ
  | 0 => [1]
  | i+1 => step (rateN p i) 0 0 (cN p i)

theorem step_getD (r : ℕ) : ∀ (c : List ℕ) (d prev e : ℕ),
    (step r d prev c).getD e 0 =
      c.getD e 0 + (d+e)*r*(if e = 0 then prev else c.getD (e-1) 0)
  | [], d, prev, 0 => by simp [step]
  | [], d, prev, e+1 => by simp [step]
  | x :: xs, d, prev, 0 => by simp [step]
  | x :: xs, d, prev, e+1 => by
    rw [step, List.getD_cons_succ, step_getD r xs (d+1) x e]
    rcases e with _ | e
    · simp only [if_true, List.getD_cons_succ, Nat.add_one_ne_zero, if_false]
      rw [show (x :: xs).getD 0 0 = x from rfl]
    · simp only [Nat.add_one_ne_zero, if_false, List.getD_cons_succ, Nat.add_sub_cancel]; ring_nf

theorem coeff_eq (p : Profile) : ∀ i d, p.coeff i d = ((cN p i).getD d 0 : ℚ) / 2048^d
  | 0, 0 => by simp [Profile.coeff, cN]
  | 0, d+1 => by simp [Profile.coeff, cN]
  | i+1, 0 => by
    rw [cN, step_getD]
    have e := coeff_eq p i 0
    simp only [Profile.coeff, pow_zero, div_one] at e ⊢
    cases i <;> simp_all [Profile.coeff]
  | i+1, d+1 => by
    rw [cN, step_getD, if_neg (by omega), Profile.coeff, coeff_eq p i (d+1), coeff_eq p i d,
      rate_eq, Nat.add_sub_cancel]
    push_cast; field_simp; ring

/-- The trimmed degree with a decidable condition. -/
def degB (h m : ℕ) : ℕ := if h = 11 ∧ 12 ≤ m then m-2 else m

theorem degree_eq (h m : ℕ) : degree h m = degB h m := by
  unfold degree degB trim
  by_cases c : h = 11 ∧ 12 ≤ m
  · rw [if_pos c, if_pos c]
  · rw [if_neg c, if_neg c]

def sizesB (n h : ℕ) (c : Fin 9) : Finset ℕ :=
  (Icc 3 (n+2)).filter (fun m => Return.OrbitBill.classOf m = c ∧ degB h m ≤ n)

theorem sizes_eq (n h : ℕ) (c : Fin 9) : sizes n h c = sizesB n h c := by
  unfold sizes sizesB
  exact Finset.filter_congr fun m _ => by rw [degree_eq]

/-- The census mass read from a numerator table: `unitCap k * num[recent*8+high*2+mid] / 2^256`. -/
def massOf (k : Fin 3) (num : List ℕ) (p : Profile) : ℚ :=
  Load.unitCap k * (num.getD (p.recent*8+p.high*2+p.mid) 0 : ℚ) / 2^256

/-- The integer moment of a numerator table at degree `d` over the grid of width `n`. -/
def SN (num : List ℕ) (n d : ℕ) : ℕ :=
  ∑ a ∈ range (n+1), ∑ b ∈ range 4, ∑ c ∈ range 2,
    num.getD (a*8+b*2+c) 0 * (cN ⟨a,b,c⟩ n).getD d 0

theorem total_eq (k : Fin 3) (num : List ℕ) (n j d : ℕ) :
    LateCount.Full.total (grid n) (massOf k num) k n j d =
      Load.unitCap k * 2 / 2^256 * (degreeScale k.val (j+1) / 2048)^d * (SN num n d : ℚ) := by
  unfold LateCount.Full.total grid SN
  rw [sum_image (fun x _ y _ e => by
    obtain ⟨a,b,c⟩ := x; obtain ⟨a',b',c'⟩ := y
    simp only [Profile.mk.injEq] at e; obtain ⟨rfl,rfl,rfl⟩ := e; rfl)]
  rw [sum_product, sum_congr rfl fun a _ => sum_product _ _ _]
  simp only [Profile.quote, coeff_eq, massOf, Nat.cast_sum, Nat.cast_mul, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [div_pow]; ring

abbrev orderedB (j : Fin 44) (m : Fin 9) : Prop :=
  40 ≤ j.val ∨ m.val + 3 ≤ if j.val ≤ 35 then min 10 (43-j.val) else 10

/-- The projected bill of one Late row at the mass `massOf k num`, in kernel-reducible form:
the moments are natural numbers and only a few rational operations remain. -/
def billN (j : Fin 44) (k : Fin 3) (i : Fin 28) (num : List ℕ) : ℚ :=
  scale k i * ∑ m : Fin 9, if orderedB j m then 0 else
    (∑ s ∈ sizesB (i.val+1) (span j.val) m,
      (shapeCount (span j.val) s:ℚ) * (Load.unitCap k * 2 / 2^256 *
        (degreeScale k.val (j.val+1) / 2048)^(degB (span j.val) s) *
        (SN num (i.val+1) (degB (span j.val) s) : ℚ)))
      * leafFactor (i.val+1) (j.val+1)

theorem bill_eq (j : Fin 44) (k : Fin 3) (i : Fin 28) (num : List ℕ) :
    scale k i * ∑ m : Fin 9, (if ordered j m then 0 else
      projectedBill (i.val + 1) j.val (span j.val) m
        (LateCount.Full.total (grid (i.val + 1)) (massOf k num) k (i.val + 1) j.val)) =
      billN j k i num := by
  unfold billN
  congr 1
  refine sum_congr rfl fun m _ => ?_
  by_cases o : ordered j m
  · rw [if_pos o, if_pos (show orderedB j m from o)]
  · rw [if_neg o, if_neg (show ¬ orderedB j m from o), projectedBill, sizes_eq]
    simp only [degree_eq, total_eq]

end ProjBill
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late

open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.ProjBill in
#print axioms bill_eq
