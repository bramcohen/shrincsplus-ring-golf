import Uniform2754IncompletePrefixSnapshot
import Uniform2754IncompletePrefixAssemble
import Uniform2754IncompletePrefixAutomatic
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem

abbrev Index (j : Fin 44) (k : Fin 3) (L q : ℕ) :=
  ↥(Layout.catalog j k L q) × ↥(snapshots j k q)

def actual (x : Index j k L q) := Layout.attach x.1 (basis k x.2.val)

def primary (x : Index j k L q) := (actual x).stem k j L

theorem primaryCover (j : Fin 44) (k : Fin 3) (L q : ℕ) :
    PrimaryCover (primary (j:=j) (k:=k) (L:=L) (q:=q)) (fun _ => 1) j k L := by
  apply Layout.assemble (fun _ (s : ↥(snapshots j k q)) => basis k s.val) (fun _ _ => 1)
  intro z w e d _
  let s : ↥(snapshots j k q) := ⟨snapshot j k z,recorded e⟩
  have nn (a : ↥(snapshots j k q)) : 0 ≤ Masks.ind ((basis k a.val).holds z) := by
    unfold Masks.ind
    split <;> norm_num
  simp only [NNRat.coe_one,one_mul]
  refine le_trans ?_ (single_le_sum (s:=univ) (fun i _ => nn i) (mem_univ s))
  have ok : (basis k s.val).holds z := recognized.mpr rfl
  rw [Masks.ind,if_pos ok]

theorem primaryKnown (x : Index j k L q) (time : j.val+1+11 ≤ 46) :
    (primary x).Known k (j.val+1) :=
  (actual x).known time (basisReady x.1 x.2.val)

theorem primaryRates {h : ℕ} (x : Index j k L q) (time : j.val+1+11+h ≤ 46) :
    (primary x).Rates k (j.val+1) (slotsHere L h) ((actual x).rate k j L) :=
  (actual x).rates (basisReady x.1 x.2.val) time

#print axioms primaryCover
#print axioms primaryKnown
#print axioms primaryRates
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
