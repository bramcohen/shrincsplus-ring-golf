import ReaderMeasureSeedFactory2752
import Uniform2752NonceCleanPair
import SignLogInstalledGridBackground2752

/-! Compare the actual signing top pair and the cleaned posterior carry. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf Finset
open Alias29.U2752 (legacy2752 SignerLog Top)
open Alias29.U2752.Coupled (fillFree)
open Alias29.Contest (extend)
open Alias29.Images.Tree (seed128)
open Alias29.U2754.Images (Address Bank RawTable install request untouched)
open Uniform2752.Reader.PlaceLayers (cls cls_prfL)
open Uniform2752.Reader.FocusedFoot (extra_scan_fixed)
open Uniform2752.Reader.ConcreteKernel (cleanTab)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (Payload carryOfTop carryOfTop_eq_pair)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (class_cell)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (SignedRow Menu Supplier)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (normalized mixed scan scanTags treeList)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
  (request_low)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

theorem normalized_install {D : Finset Query} (sd : BitVec 128)
    (sites : ∀ p, request sd p ∈ D) (raw : RawTable) (x : Tables D) :
    normalized raw (extend D ∅ (install sd D sites raw x)) = normalized raw (extend D ∅ x) := by
  let H := extend D ∅ (install sd D sites raw x)
  let G := extend D ∅ x
  have same (q : Query) (off : ∀ p, request sd p ≠ q) : H q = G q := by
    by_cases inside : q ∈ D
    · simp only [H, G, extend, dif_pos inside]
      exact untouched sd D sites raw x ⟨q, inside⟩ off
    · simp only [H, G, extend, dif_neg inside]
  have leaf : mixed raw H = mixed raw G := by
    funext q
    unfold mixed Uniform2752.Reader.PM.UpperWalk.mix
    by_cases classified : (cls q).isSome
    · rw [if_pos classified, if_pos classified]
      apply same
      intro p eq
      have c : cls (request sd p) = none :=
        cls_prfL false p.1.1.val p.1.2.1.val p.1.2.2.val p.2.val sd
      rw [← eq, c] at classified
      cases classified
    · rw [if_neg classified, if_neg classified]
  refine (extra_scan_fixed (r := raw) (h := H) (g := G)
    (fun q _ => congrFun leaf q) ?_).1
  intro q mem
  have k := treeList (scan raw H) H (Top.scan_queries scanTags _) q mem
  have tag := (class_cell (q := q) (.inr k.1)).2
  have low : q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4 :=
    tag.elim (fun l => .inl l.1) (fun r => .inr r.1)
  apply same
  intro p eq
  rw [← eq, request_low] at low
  omega

theorem reference_eq_extend {D : Finset Query} {coin : Draw} (u : Snapshot D coin)
    (hb : Bank.book ⊆ D) :
    u.reference hb =
      extend D ∅ (install (seed128 0) D (Snapshot.cover hb 0) u.raw u.posteriorOrdinary) := by
  funext q
  simp [Snapshot.reference, Snapshot.installed, Snapshot.posteriorOrdinary, Proposal.input, fillFree, extend]

theorem clean_pair_reference {D : Finset Query} {coin : Draw} (u : Snapshot D coin)
    (hb : Bank.book ⊆ D) :
    normalized u.raw (extend D ∅ (cleanTab u.posteriorOrdinary)) =
      normalized u.raw (u.reference hb) := by
  rw [SignedRow.clean_normalized, u.reference_eq_extend hb]
  exact (normalized_install (seed128 0) (Snapshot.cover hb 0) u.raw u.posteriorOrdinary).symm

theorem source_pair_carry (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign) {coin : Draw}
    (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (menu : Menu Supplier.Var) :
    carryOfTop u.raw u.posteriorOrdinary = fun s _ _ _ _ =>
      ⟨Top.markFor (posteriorSourceWith a Q input u payload owner menu).pair s.2.2.2.val,
        Top.token_lt _⟩ := by
  rw [carryOfTop_eq_pair, u.clean_pair_reference (bank a Q)] <;> rfl

#print axioms normalized_install
#print axioms source_pair_carry

end
end Uniform2752.Reader.Prep.Measure.Snapshot
