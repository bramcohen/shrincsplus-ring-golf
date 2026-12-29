import SignLogCapTail2752
import SignLogTargetTail2752
import SignLogTargetReplay2752

/-!
The stage model of the capped tail (`LogCapTail.CapStageModel`) at the target stages
`SignerLog.Scan.TargetStages.visit`, the visit of the capped covers `BootPaths.actualCover` and
`RootPaths.actualCover` (`docs/reduction/CapCoverAudit2752.md` §1).

All four fields come from existing proofs:

* `loaded` is `TargetStages.tailLoaded`, and `compose` is `TargetStages.compose`.
* `guarded` is `TargetStages.guarded`. The two `guardAt` are equal because the three copies of
  `addr` (`LogCapTail`, `LogRows`, `TargetStages`) agree at every stage, and the two `permitted`
  have the same body.
* `replay` is `TargetStages.replay`, moved from the target regions to the capped tail's
  regions. The capped tail puts key-tree coordinates in the common region `C` rather than in a
  stage region `R`. So each target region lies inside the matching union of capped regions
  (`region_sub`), and locality transfers through `within_mono`. The two message-freedom fields
  are the capped tail's own `noMsgC` and `noMsgR`.

There are no hypotheses.
-/

namespace Alias29.U2752.LogCap.StageModel
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.Phys (ReplayFacts liftD liftD_mono)
open Uniform2752.SignRows (Stages within_mono)
open Uniform2752.KeyTreeSep (KeyWord)
open Uniform2754.Calls.Digest (Stage)
open scoped Classical
set_option autoImplicit false

theorem addr_target (k : ℕ) (p : Place) :
    Uniform2752.GiveUp.Phys.LogCapTail.addr k p =
      Alias29.U2752.SignerLog.Scan.TargetStages.addr k p := by
  rcases k with _|_|_|k <;> rfl

theorem addr_rows (k : ℕ) (p : Place) :
    Uniform2752.GiveUp.Phys.LogCapTail.addr k p = Uniform2752.GiveUp.LogRows.addr k p := by
  rcases k with _|_|_|k <;> rfl

/-- The two stage guards are the same predicate. -/
theorem guardAt_eq :
    Uniform2752.GiveUp.Phys.LogCapTail.guardAt =
      Alias29.U2752.SignerLog.Scan.TargetStages.guardAt := by
  funext j p q
  show Uniform2752.GiveUp.Phys.LogCapTail.permitted
      (Uniform2752.GiveUp.Phys.LogCapTail.addr j p) q =
    Alias29.U2752.SignerLog.Scan.TargetStages.permitted (Uniform2752.GiveUp.LogRows.addr j p) q
  rw [addr_rows]
  rfl

section Regions
variable {s : MachineState} {D : Finset Query}

theorem common_sub {d : D} (hd : d ∈ Alias29.U2752.SignerLog.Scan.TargetStages.C s D) :
    d ∈ Uniform2752.GiveUp.Phys.LogCapTail.C s D :=
  Or.inr hd

/-- A target stage coordinate is either a key-tree coordinate, which the capped tail counts as
common, or a capped stage coordinate. -/
theorem region_sub {k : ℕ} {p : Place} {d : D}
    (hd : d ∈ Alias29.U2752.SignerLog.Scan.TargetStages.R D k p) :
    d ∈ Uniform2752.GiveUp.Phys.LogCapTail.C s D ∨
      d ∈ Uniform2752.GiveUp.Phys.LogCapTail.R D k p := by
  obtain ⟨hk, e⟩ := hd
  by_cases key : KeyWord d.val
  · exact Or.inl (Or.inl key)
  · exact Or.inr ⟨hk, by rw [addr_target]; exact e, key⟩

end Regions

/-- Replay facts move from the target regions to the capped tail's regions. -/
theorem replay_transfer {O Out : Type} {s : MachineState} {D : Finset Query}
    {visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
    {S : Salt → BitVec 256 → Stages O Out}
    (rf : ReplayFacts s visit S (Alias29.U2752.SignerLog.Scan.TargetStages.C s D)
      (Alias29.U2752.SignerLog.Scan.TargetStages.R D)) :
    ReplayFacts s visit S (Uniform2752.GiveUp.Phys.LogCapTail.C s D)
      (Uniform2752.GiveUp.Phys.LogCapTail.R D) where
  compose := rf.compose
  ok3 := rf.ok3
  ok2 := rf.ok2
  ok1 := rf.ok1
  carry3 := rf.carry3
  carry2 := rf.carry2
  loc3 x sa a q := by
    refine within_mono (liftD_mono ?_) _ (rf.loc3 x sa a q)
    rintro d (h|h)
    · exact Or.inl (common_sub h)
    · rcases region_sub (s := s) h with h|h
      · exact Or.inl h
      · exact Or.inr h
  loc2 x sa a q o := by
    refine within_mono (liftD_mono ?_) _ (rf.loc2 x sa a q o)
    rintro d ((h|h)|h)
    · exact Or.inl (Or.inl (common_sub h))
    · rcases region_sub (s := s) h with h|h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
    · rcases region_sub (s := s) h with h|h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  loc1 x sa a q o := by
    refine within_mono (liftD_mono ?_) _ (rf.loc1 x sa a q o)
    rintro d (((h|h)|h)|h)
    · exact Or.inl (Or.inl (Or.inl (common_sub h)))
    · rcases region_sub (s := s) h with h|h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
    · rcases region_sub (s := s) h with h|h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr h)
    · rcases region_sub (s := s) h with h|h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr h
  noMsgC := Uniform2752.GiveUp.Phys.LogCapTail.noMsgC s
  noMsgR := Uniform2752.GiveUp.Phys.LogCapTail.noMsgR s

/-- The capped tail's stage model at the target stages, for every key and message. -/
theorem capStageModel (sk : SecretKey) (m : Message) :
    Uniform2752.GiveUp.Phys.LogCapTail.CapStageModel SignerLog.sub
      Alias29.U2752.SignerLog.Scan.TargetStages.visit
      Alias29.U2752.SignerLog.Scan.TargetStages.S sk m where
  loaded := Alias29.U2752.SignerLog.Scan.TargetStages.tailLoaded sk m
  compose := Alias29.U2752.SignerLog.Scan.TargetStages.compose sk m
  guarded := by
    have g := Alias29.U2752.SignerLog.Scan.TargetStages.guarded sk m
    rw [guardAt_eq]
    exact ⟨g.g3, g.g2, g.g1, g.g0⟩
  replay D hD := by
    have cover : Alias29.U2752.SignerLog.Scan.TargetStages.Covers D := by
      unfold Alias29.U2752.SignerLog.Scan.TargetStages.Covers
      unfold Uniform2752.GiveUp.Phys.LogCapTail.Covers at hD
      exact hD
    exact replay_transfer
      (Alias29.U2752.SignerLog.Scan.TargetStages.replay sk m _ cover)

#print axioms addr_target
#print axioms addr_rows
#print axioms guardAt_eq
#print axioms region_sub
#print axioms replay_transfer
#print axioms capStageModel

end Alias29.U2752.LogCap.StageModel
