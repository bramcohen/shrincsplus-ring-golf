import SignLogCapSeekPair2752

/-! The capped owner matched block, from offset 90 at a nonroot frame to the insert call
at offset 132, as a stopped-interpreter prefix with one HASH. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.PathWindow (slice slice_at slice_run)
open Signer.Scan.Stores.OwnerOffer (Tree)
open TopHash (Space Parsed PairReady pairState pairResult pairWords packet)
open Uniform2752.JoinLabel (Fits divisor)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

def pairAt (t : Tree) := TopSeek.loc (Site.owner t).seek 90

theorem pair_code (t : Tree) : CodeAt image (pairAt t) pairWords90 := by
  cases t <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem pair_clear (t : Tree) (u : MachineState) (lo : (pairAt t).toNat ≤ u.pc.toNat)
    (hi : u.pc.toNat < (pairAt t).toNat + 4 * pairWords90.length) : ¬ ownerStop u := by
  have band := And.intro lo hi
  rintro (e|e) <;> rw [e] at band <;> cases t <;> exact absurd band (by decide)

theorem pair_slice (t : Tree) : CodeAt (slice (pairAt t) pairWords90) (pairAt t) pairWords90 := by
  cases t <;> exact slice_at (by decide) (by decide) (by decide)

theorem pair_lift (t : Tree) (h : Hash) {s u : MachineState} {n c : Nat}
    (run : Steps (slice (pairAt t) pairWords90) s n c u) : Prefix image h ownerStop s u n :=
  ((slice_run (pair_code t) (pair_clear t) run).2.sound h).1

theorem pair_end (t : Tree) : pairAt t - 136 + 236 + 68 = (Site.owner t).insertPC := by
  cases t <;> decide

theorem pair_insert (t : Tree) (h : Hash) {s : MachineState} {m : Nat}
    (pc : s.pc = pairAt t) (ready : PairReady s) (space : Space s)
    (fit : Fits m) (eq : TopHash.modulus s = divisor m) :
    ∃ v u, Prefix image h ownerStop s u 42 ∧ u.pc = (Site.owner t).insertPC ∧
      Parsed s v (h (packet (pairWords s))) (s.getReg .x17) (s.getReg .x18) ∧
      TopHash.slot v = TopHash.slot s ∧
      CapEntry v u (h (packet (pairWords s))) (s.getReg .x17) (s.getReg .x18) m := by
  have fs := front_of (pairAt t) (pair_slice t)
  have fi := front_of (pairAt t) (pair_code t)
  have pc' : s.pc = pairAt t - 136 + 136 := by rw [pc]; bv_omega
  have call := fs.call ready pc'
  have p1 := pair_lift t h call.prep
  have op : fetch image (pairState s (pairAt t - 136)) = some (.base .ECALL) := fi.hash _ rfl
  have go : ¬ ownerStop (pairState s (pairAt t - 136)) := by
    have e : (pairState s (pairAt t - 136)).pc = pairAt t - 136 + 188 := rfl
    rintro (f|f) <;> rw [e] at f <;> cases t <;> exact absurd f (by decide)
  have p2 := Prefix.hash (h := h) go op call.ports.mode call.valid
  rw [call.input] at p2
  obtain ⟨run, next, data⟩ := fs.reply ready pc' (h (packet (pairWords s)))
  have p3 := pair_lift t h run
  obtain ⟨room, pos, md⟩ := space.move data.toFrame
  have blk : CodeAt (slice (pairAt t) pairWords90) (pairAt t - 136 + 236) capStoreWords := by
    rw [show pairAt t - 136 + 236 = pairAt t + 100 by bv_omega]
    exact store_of _ (pair_slice t)
  have p4 := pair_lift t h (capSteps room blk next)
  refine ⟨_, _, ((p1.trans p2).trans p3).trans p4, (pair_end t), data, pos,
    Parsed.capEntry data room fit (md.trans eq) _⟩

#print axioms pair_insert
end Alias29.U2752.LogHeads.Bucket.Site.S11
