import VerifierBudgetFrames

/-! Reduce the 2,752-byte verifier's resource limits to the four
draw-to-tree intervals. The loader and all five path segments are
included here, with the same profile and fixed HASH at every exit. -/
namespace Alias29.U2752.Verifier.LayerBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted good)
open Descriptors (profileIndex)
open PathBudget (treeBlocks treeOrdinary)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

/-- The remaining machine obligation. Each run starts at PC 8188
and may terminate early. Only a continuing run must establish
the entry to the tree at PC 11008. -/
def Layers (z : MachineState) (pk : PublicKey) (a : Accepted)
    (w : Wire.Sig2752 (profileIndex a)) (h : Hash) :=
  ∀ (l : Fin 4) (s : MachineState), Before z pk a w l s →
    FixedSegment image h (After z pk a w l) s (blocks l) (ordinary l)

variable {z s : MachineState} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}
  {pk : PublicKey} {h : Hash}

theorem Layers.next (run : Layers z pk a w h) (l : Fin 3)
    (d : Before z pk a w l.castSucc s) :
    FixedSegment image h (Before z pk a w l.succ) s
      (charges (profileIndex a) l.castSucc) (costs (profileIndex a) l.castSucc) :=
  (run _ _ d).bind (fun _ p => (lower l p).fixed h)

theorem Layers.finish (run : Layers z pk a w h) (d : Before z pk a w 3 s) :
    FixedSegment image h (fun _ => False) s
      (charges (profileIndex a) 3) (costs (profileIndex a) 3) :=
  (run _ _ d).bind (fun _ p => (last p).fixed h)

theorem Layers.tail (run : Layers z pk a w h) (d : Before z pk a w 0 s) :
    FixedSegment image h (fun _ => False) s
      (four (charges (profileIndex a))) (four (costs (profileIndex a))) :=
  (run.next 0 d).bind fun _ e =>
    (run.next 1 e).bind fun _ f =>
      (run.next 2 f).bind fun _ g => run.finish g

/-- Index the obligations by the parsed signature. Rejected digests
and noncanonical inputs require no layer proof. -/
def Remaining (kg sg : Image) :=
  ∀ (h : Hash) (input : ShrincsGolf.Input size .verify) (g : good (Locate.answer h input)),
    let a : Accepted := ⟨Locate.answer h input,g⟩
    let z := initialState (submission kg sg image) .verify input
    ∀ w : Wire.Sig2752 (profileIndex a), Wire.unpack _ input.2.2 = some w →
      Layers z input.2.1 a w h

variable {kg sg : Image}

theorem close (run : Remaining kg sg) (h : Hash) (input : ShrincsGolf.Input size .verify) :
    let z := initialState (submission kg sg image) .verify input
    FixedSegment image h (fun _ => False) z 2257 208619 := by
  intro z
  by_cases bad : ∀ g : good (Locate.answer h input),
      Wire.unpack (profileIndex ⟨Locate.answer h input,g⟩) input.2.2 = none
  · have first := LoadedPath.all_inputs kg sg input h
    refine (first.bind (b' := 0) (o' := 0) ?_).weaken (by decide) (by decide)
    rintro _ ⟨g,w,e,_⟩
    rw [bad g] at e
    contradiction
  · obtain ⟨g,parsed⟩ := not_forall.mp bad
    obtain ⟨w,ok⟩ := Option.ne_none_iff_exists'.mp parsed
    obtain ⟨t,i,c,d,_,hc,pre⟩ := LoadedPath.from_loader kg sg input h g w ok
    have post := (run h input g w ok).tail (start d)
    let k := profileIndex ⟨Locate.answer h input,g⟩
    refine (pre.segment.bind (b' := four (charges k)) (o' := four (costs k)) ?_).weaken
      (profiles k).1.le ((Nat.add_le_add_right hc _).trans (profiles k).2.2)
    rintro _ rfl
    exact post

theorem limits (run : Remaining kg sg) :
    let s := submission kg sg image
    s.VerificationCycles 502029 ∧
    502029 ≤ s.sizes.signature * VERIFICATION_CYCLES_PER_BYTE ∧
    s.VerificationCompressionLimit ∧
    ∀ (h : Hash) (input : ShrincsGolf.Input s.sizes .verify),
      (evalWithAnswerFn h (s.run .verify input)).cycles < CYCLE_LIMIT := by
  apply fixed_candidate_limits (o := 208619) rfl (by decide)
  intro h input
  rw [VerifyPlan.candidate_counts.2.2.1]
  exact close run h input

end Alias29.U2752.Verifier.LayerBudget
