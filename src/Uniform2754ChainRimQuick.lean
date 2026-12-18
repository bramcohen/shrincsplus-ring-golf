import Uniform2754ChainRimProfile
import Alias29ContactsPairRankProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack



def quickCount (b : ℕ) (t : Fin 4 → ℕ) (r : Run) :=
  let a := r.atom 1
  if readily b t a.visit then spanCount b t a.lo a.hi else 0

theorem quickCount_eq (b : Fin 11) (a : Fin (radix b.val)) (x : Masks.Mask) (r : Run) :
    quickCount b.val (testRank b.val a x) r = stamp b a x r := by
  have ht : ∀ i,testRank b.val a x i ≤ Paths.cap b.val + 1 := by
    intro i
    unfold testRank
    split
    · exact le_trans (Paths.bounded b.val a _) (Nat.le_succ _)
    exact le_rfl
  have z := Paired.countValue _ _ (.plain r) ht
  rw [Paired.oneFast _ _ ht] at z
  change (quickCount b.val (testRank b.val a x) r:ℚ) = _ at z
  have z' : (quickCount b.val (testRank b.val a x) r:ℚ) = stamp b a x r := by
    have ht' := stamp_eq b a x r
    unfold tested avg at ht'
    simp only [Fintype.card_fin] at ht'
    have pos : 0 < (radix b.val:ℚ) := by exact_mod_cast (Paths.limits b.val).1
    exact z.trans ((div_left_inj' pos.ne').mp ht')
  exact_mod_cast z'

def quickRate (v : Status) (A D : Prop) [Decidable A] [Decidable D] (n : ℕ) (r : Run) :=
  @ite ℕ (Cohorts.gate v A D r) (by unfold Cohorts.gate; infer_instance)
    ((if r=.dark then (if v.live then 16 else 65536) else (r.atom 1).copies) *
      (if r.wide then n else 1)) 0

theorem quickRate_eq (v : Status) (A D : Prop) [Decidable A] [Decidable D] (n : ℕ) (r : Run) :
    quickRate v A D n r = rate v A D n r := by
  by_cases h : Cohorts.gate v A D r <;> simp [quickRate,rate,h]

def quickLine (v : Status) (u : ℕ) (A D : Prop) [Decidable A] [Decidable D] (n b : ℕ)
    (t : Fin 4 → ℕ) : Linear :=
  let M := (Paired.menu v u b).dedup
  let f := fun r => quickRate v A D n r * quickCount b t r
  ⟨(M.map fun r => if still v r then 0 else f r).sum,
    (M.map fun r => if still v r then f r else 0).sum⟩

theorem quickLine_eq (v : Status) (u : ℕ) (A D : Prop) [Decidable A] [Decidable D] (n : ℕ)
    (b : Fin 11) (a : Fin (radix b.val)) (x : Masks.Mask) :
    quickLine v u A D n b.val (testRank b.val a x) = axisLine v u A D n b a x := by
  have eq (f : Run → ℕ) :
      ((Paired.menu v u b.val).dedup.map f).sum = ∑ r ∈ (Paired.menu v u b.val).toFinset, f r := by
    rw [←List.sum_toFinset _ (List.nodup_dedup _)]
    apply sum_congr _ (fun _ _ => rfl)
    ext i
    simp
  simp only [quickLine,axisLine,eq,quickRate_eq,quickCount_eq]

def quickProfile (u b n : ℕ) (t : Fin 4 → ℕ) : LineTriple :=
  ⟨quickLine .centered u False False n b t,
   quickLine .pending u True False n b t,quickLine .pending u True True n b t⟩

theorem quick_eq (u : ℕ) (b : Fin 11) (n : ℕ) (x : Masks.Mask)
    (hn : (b.val < 8 ∧ (n=0 ∨ n=2)) ∨ n=1) (a : Fin (radix b.val)) :
    quickProfile u b.val n (testRank b.val a x) = (profiles u b n x hn).data a := by
  simp only [quickProfile,quickLine_eq,profiles]

