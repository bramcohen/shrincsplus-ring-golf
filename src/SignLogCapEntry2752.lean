import SignLogIndexedBootCounts2752
import SignLogCapSeed2752

namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

section
open SignerLog (image sub)
open SignerLog.Scan
open Alias29.U2752.Signer hiding image
open Alias29.U2752.Signer.Scan
open Alias29.U2752.SignerLog.Log (LOG)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark)
variable {s tree v : MachineState} {mark : Mark} {sk : SecretKey} {m : Message}
    {h : Hash} {a b c : ℕ}

def PackedChoice (s : MachineState) : Prop :=
  PadZero s ∧ Top.quotient (chosenPair s).1 < 2^62 * 190214365 ∧
    Top.quotient (chosenPair s).2 < 2^62 * 190214365

theorem selected {input : ShrincsGolf.Input sub.sizes .sign} (h : Hash)
    (d : Chosen (initialState sub .sign input) mark tree)
    (pack : PackedChoice tree)
    (zero : tree.getMem LOG = 0)
    (words : ∀ x : Word, x = 16 ∨ x = 24 → tree.getMem x = (initialState sub .sign input).getMem x) :
    FixedSegment image h (LogCap.Ready (initialState sub .sign input) tree h mark 0 0)
      (tree.setPC 0x1018) 1 55529 := by
  have same := SignerLog.Scan.legacy_initial input
  rw [same] at d words ⊢
  obtain ⟨u,j,c,_,cap,run,⟨_,built⟩,saved,counts,tokens,frame⟩ :=
    BootProof.selected_counts (input := input) d
  have data : SavedPath.Data tree u :=
    ⟨saved,(PathData.loaded input).transfer fun x lo _ =>
      counts.frame x (.inr (.inr (by omega)))⟩
  have low (x : Word) (hx : x = 16 ∨ x = 24) :
      u.getMem x = (initialState legacy2752 .sign input).getMem x :=
    (frame x (.inl (by rcases hx with rfl|rfl <;> decide))).trans (words x hx)
  have blank : PadZero u := by
    intro x hx
    have := hx.bounds
    exact (frame x (.inr (by omega))).trans (pack.1 x hx)
  have tail := counted built counts (BeforeSeed.initial input)
    ⟨chosenPair tree,⟨d.selected.symm,rfl⟩,tokens,pack.2⟩ blank
    ((frame LOG (by decide)).trans zero) data low h
  exact (FixedSegment.steps run tail).weaken le_rfl (by omega)
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image sub)
open Uniform2752.Digest (Mark)
private theorem at_entry :
    CodeAt image 0x1000 (Signer.Entry.callCode ++ [0x00051463,0x3580006f]) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

structure TopBack (entry tree : MachineState) (mark : Mark) (t : MachineState) : Prop where
  pc : t.pc = 0x1010
  hit : t.getReg .x10 ≠ 0 → t = tree ∧ Signer.Scan.Chosen entry mark t ∧
    t.getMem SignerLog.Log.LOG = 0 ∧
    ∀ x : Word, x = 16 ∨ x = 24 → t.getMem x = entry.getMem x

structure PackedTopBack (entry tree : MachineState) (mark : Mark) (t : MachineState) : Prop
    extends TopBack entry tree mark t where
  pack : t.getReg .x10 ≠ 0 → PackedChoice t

theorem top_exit {x : ShrincsGolf.Input sub.sizes .sign} {tree t : MachineState}
    {mark : Mark} (h : Hash) (d : PackedTopBack (initialState sub .sign x) tree mark t) :
    FixedSegment image h (Ready (initialState sub .sign x) tree h mark 0 0) t 1 55530 := by
  have op : fetch image t = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch_at at_entry 4 _ rfl t d.pc).trans rfl
  by_cases zero : t.getReg .x10 = 0
  · let u := t.setPC 0x1014
    have step : ordinaryStep t (.base (.BNE .x10 .x0 8)) = some u := by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,zero,
        show t.getReg .x0 = 0 from rfl,d.pc] <;> rfl
    have jump : fetch image u = some (.base (.JAL .x0 0x358)) :=
      (CodeAt.fetch_at at_entry 5 _ rfl u rfl).trans rfl
    have run : Steps image t 2 2 (u.setPC 0x136c) := .step op step (.step jump rfl (.refl _))
    have stop := (reject installed.exit h (u.setPC 0x136c) rfl).bind
      (final := Ready (initialState sub .sign x) tree h mark 0 0)
      (b' := 0) (o' := 0) (fun _ no => no.elim)
    exact (FixedSegment.steps run stop).weaken (by decide) (by decide)
  · obtain ⟨eq,chosen,empty,words⟩ := d.hit zero
    subst tree
    have step : ordinaryStep t (.base (.BNE .x10 .x0 8)) = some (t.setPC 0x1018) := by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,
        bne_iff_ne,show t.getReg .x0 = 0 from rfl,d.pc,if_pos zero] <;> rfl
    have run : Steps image t 1 1 (t.setPC 0x1018) := .step op step (.refl _)
    exact .steps run (selected (input := x) h chosen (d.pack zero) empty words)

theorem entry {x : ShrincsGolf.Input sub.sizes .sign} {tree : MachineState}
    {h : Hash} {mark : Mark}
    (top : FixedSegment image h (PackedTopBack (initialState sub .sign x) tree mark)
      (Signer.Entry.treeState (initialState sub .sign x)) 609051 4288985052) :
    FixedSegment image h (Ready (initialState sub .sign x) tree h mark 0 0)
      (initialState sub .sign x) 609052 4289040586 := by
  have code : CodeAt image 0x1000 Signer.Entry.callCode := CodeAt.sub at_entry 0 4 (by decide)
  have run : Steps image (initialState sub .sign x) 4 4
      (Signer.Entry.treeState (initialState sub .sign x)) :=
    symRun_sound Signer.Entry.setup code _ (initialState_pc _ _ _) True.intro
  exact .steps run (top.bind (b' := 1) (o' := 55530) fun _ d => top_exit (x := x) h d)
end

end Alias29.U2752.LogCap
