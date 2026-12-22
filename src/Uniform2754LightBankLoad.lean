import Uniform2754LightFeeBank
import Uniform2754LightDirectSources
import Uniform2754LightUnpackedRetained

/-! UNTESTED. Numeric tables supply the source fields of the retained
invoice. The two flags can use different fee banks. No separate fee,
source digit, ticket, or prefix width certificate is required. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

open Reentry.Partial Reentry.Partial.Flex WideFinal
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)

structure BankLoad where
  cuts : Thresholds
  bases : Fin 3 → ℕ → Menu
  depth : ℕ
  cut : ℕ → ℕ
  cold : Window → ℕ → ℕ → ℕ
  hot : Window → ℕ → ℕ → ℕ
  quiet : Window → ℕ → ℕ → ℕ
  weight : Bool → Fin 3 → Fin 4 → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  bank : Bool → FeeArrays.Bank

namespace BankLoad

def cells (A : BankLoad) (q : ℕ) (h : Bool) (i : Fin 3) : CellMirrors :=
  ⟨A.cold, A.hot, A.quiet, A.weight h i, FeeArrays.indexed (A.bank h) gridUnit q A.cut⟩

def load (A : BankLoad) (t : Fin 28) : FittedLoad :=
  let q := t.val+1
  ⟨A.cuts, CellMirrors.common (A.cells q false) A.depth q false true,
    fun h w => CellMirrors.common (A.cells q h) A.depth q h false w * 3999, A.bases⟩

/-- Choose a cheaper digit split for evaluation without changing the fitted load. -/
theorem load_depth (A : BankLoad) (t : Fin 28) (d : ℕ) :
    ({ A with depth := d } : BankLoad).load t = A.load t := by
  have same (M : Fin 3 → CellMirrors) (q : ℕ) (h fst : Bool) :
      CellMirrors.common M d q h fst = CellMirrors.common M A.depth q h fst := by
    funext w
    simp only [CellMirrors.common, CellMirrors.digit, tableDigit, sparseTable_eq]
  simp only [load, same] <;> rfl

#print axioms load_depth

structure Valid (A : BankLoad) (q : ℕ) : Prop where
  cut : ∀ gap, A.cut gap ≤ gap
  fees : ∀ h, FeeArrays.Certified (A.bank h) q h
  cold : ∀ z : Window, z.k+z.x ≤ q → ∀ a j, a ≤ 25 → a+j+z.x ≤ q-z.k →
    coldRows q 0 z 0 0 a j ≤ A.cold z a j
  lanes : ∀ z : Window, nearWindow z = z → z.k+z.x ≤ q → ∀ t k, t ≤ 25 → t+k ≤ z.x →
    hotRows q 0 z 0 0 t k ≤ A.hot z t k ∧ quietRows q 0 z 0 0 t k ≤ A.quiet z t k
  weight : ∀ h i (d : Fin 4) k e l, k+e+l ≤ q → ∀ s ≤ k+e+l, ∀ m < 16,
    let mask := LightMaskList.maskOf m
    let due := Partial.due h d mask
    let b := q-(k+e+l)
    d ∈ mask → s+b+due.card ≤ q → due.card*2 ≤ e+l → e+l < 26+due.card*2 →
    WideFinal.weight 5 (Event.width i) k (fun t => if t then l else e)
      q b (e+l) s due mask ≤ A.weight h i d k e l s m

theorem Valid.cells_ok {A : BankLoad} {q : ℕ} (ok : A.Valid q) (h fst : Bool) (i : Fin 3) :
    (A.cells q h i).Valid (FeeArrays.table (A.bank h) gridUnit q A.cut) i q h fst := by
  refine ⟨ok.cold, ok.lanes, ?_, ?_⟩
  · intro d k e l fit s hs m hm
    dsimp only
    intro hd _ a b c
    exact ok.weight h i d k e l fit s hs m hm hd a b c
  · intro d b s _ m hm _ p y D gap _ _ _
    rw [FeeArrays.table_eq (A.bank h) gridUnit q A.cut d b s m hm]
    exact le_rfl

theorem Valid.unpacked {A : BankLoad} {t : Fin 28} (ok : A.Valid (t.val+1))
    (pos : ∀ i, ∀ j ≤ 6, FitMenu.Positive (A.bases i j))
    (saved : t.val ≤ 18 → A.cuts = settingsAt t)
    (flight : 19 ≤ t.val → Reuse.Check grid A.cuts t) :
    (A.load t).Unpacked t := by
  have hq : t.val+1 ≤ 28 := by omega
  have fees := fun h => (ok.fees h).bound gridUnit A.cut ok.cut
  refine ⟨?_, ?_, pos, saved, flight⟩
  · exact CellMirrors.first_direct A.depth _ hq _ (A.cells _ false) (fees false) (ok.cells_ok false true)
  · exact CellMirrors.terminal_direct A.depth _ hq _ (A.cells _) fees (fun h => ok.cells_ok h false)

#print axioms Valid.unpacked
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
