import SignLogCapMenuLift2752
import SignLogCapSeekPairSite2752
import OwnerMenuCall2752

/-! The capped owner tip, offsets 65 to the mode branch: the label call into the
signer menu and the scan of the older tip records on its return, as a stopped-interpreter
prefix of the capped signer log. The tip words equal `OwnerTip.code` at the signer's own
tip addresses, and the menu words are the signer's. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.PathWindow (slice slice_at slice_run menuSlice menu_lift quiet_prefix)
open Signer.Scan.Stores.OwnerOffer (Tree)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

def tipAt (t : Tree) := TopSeek.loc (Site.owner t).seek 65

theorem tip_site (t : Tree) : Signer.OwnerMenu.Site (tipAt t) := by
  cases t
  · exact .inl (by decide)
  · exact .inr (.inl (by decide))
  · exact .inr (.inr (by decide))

theorem tip_code (t : Tree) : CodeAt image (tipAt t) Signer.OwnerTip.code := by
  cases t <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem tip_slice (t : Tree) :
    CodeAt (slice (tipAt t) Signer.OwnerTip.code) (tipAt t) Signer.OwnerTip.code := by
  cases t <;> exact slice_at (by decide) (by decide) (by decide)

theorem tip_clear (t : Tree) (u : MachineState) (lo : (tipAt t).toNat ≤ u.pc.toNat)
    (hi : u.pc.toNat < (tipAt t).toNat + 4 * Signer.OwnerTip.code.length) : ¬ ownerStop u := by
  have band := And.intro lo hi
  rintro (e|e) <;> rw [e] at band <;> cases t <;> exact absurd band (by decide)

theorem menu_clear (u : MachineState) (lo : 0x6da8 ≤ u.pc.toNat) (hi : u.pc.toNat < 0x71a0) :
    ¬ ownerStop u := by
  rintro (e|e) <;> rw [e] at lo hi <;> exact absurd (And.intro lo hi) (by decide)

theorem tip_lift (t : Tree) (h : Hash) {s u : MachineState} {n c : Nat}
    (run : Steps (slice (tipAt t) Signer.OwnerTip.code) s n c u) : Prefix image h ownerStop s u n :=
  quiet_prefix h (slice_run (tip_code t) (tip_clear t) run).2

/-- The tip call through the whole signer menu to its return at offset 72. -/
theorem tip_call (t : Tree) (h : Hash) {s : MachineState} {f a n : Nat}
    (e : Signer.OwnerMenu.EntryOn s (tipAt t) f a n) :
    ∃ u v k, Prefix image h ownerStop s v k ∧ u.pc = 0x6f60 ∧
      Signer.OwnerMenu.Back h s u v (tipAt t) f a n := by
  obtain ⟨w,u,v,first,_,head,upc,tail,back⟩ :=
    Signer.OwnerMenu.front_split (im := menuSlice) (tip_slice t) (tip_site t).even h e
  obtain ⟨k₁,p₁⟩ := menu_lift menu_clear h head
  obtain ⟨k₂,p₂⟩ := menu_lift menu_clear h tail
  exact ⟨u,v,_,((tip_lift t h first).trans p₁).trans p₂,upc,back⟩

/-- The whole tip, offsets 65 to the dispatch: label call, menu, older-record scan,
advance and mode branch. -/
theorem tip_run (t : Tree) (h : Hash) {s : MachineState} {f a n : Nat}
    (e : Signer.OwnerMenu.EntryOn s (tipAt t) f a n) :
    ∃ u v w k, Prefix image h ownerStop s w k ∧ u.pc = 0x6f60 ∧
      Signer.OwnerMenu.Back h s u v (tipAt t) f a n ∧ Signer.OwnerTip.Done v w (tipAt t) f a n := by
  obtain ⟨u,v,k,run,upc,back⟩ := tip_call t h e
  obtain ⟨w,steps,done⟩ := Signer.OwnerTip.finish (tip_slice t) back.toReturned
  exact ⟨u,v,w,_,run.trans (tip_lift t h steps),upc,back,done⟩

#print axioms tip_call
#print axioms tip_run

end Alias29.U2752.LogHeads.Bucket.Site.S11
