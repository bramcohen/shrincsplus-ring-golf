import ReaderPassingExit2752

/-! All requests of the passing verifier, with the submitted image and
the original fuel. See ReaderPassingQueries2752 and ReaderPassingExit2752. -/
namespace Alias29.U2752.Verifier.Reference
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted)
open Keygen.RootPackets (Pair)
open Descriptors (profileIndex)
open LayerBudget (Before After)
open FirstPlain (bits)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open Uniform2752.Reader.Program (queryList)
open Alias29.Contest (Programs machinePrograms)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
noncomputable section

def lowerRequests (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a))
    (i : Fin 3) (tail : Pair → List Query) (p : Pair) : List Query :=
  match screen w i.castSucc (bits h a i.castSucc p) with
  | none => [DrawEntry.request a i.castSucc p]
  | some v =>
    let c := children h a w i.castSucc v
    layerCalls h a w i.castSucc p v ++
      (PathFull.climbCalls h w i.castSucc c.lf c.tree c.leaf c.sibling ++
        match (PathFull.lower h w i c.lf c.tree c.leaf c.sibling).value with
        | none => []
        | some p' => tail p')

def lastRequests (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a)) (pk : PublicKey)
    (p : Pair) : List Query :=
  match screen w 3 (bits h a 3 p) with
  | none => [DrawEntry.request a 3 p]
  | some v =>
    let c := children h a w 3 v
    layerCalls h a w 3 p v ++
      PathFull.topCalls h w c.lf c.tree c.leaf c.sibling (Uniform2752.Digest.layout a).2 pk

def upperRequests (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a)) (pk : PublicKey) :=
  lowerRequests h a w 0 (lowerRequests h a w 1
    (lowerRequests h a w 2 (lastRequests h a w pk)))

def passing (h : Hash) (m : Message) (pk : PublicKey) (d : Decoded h m) :=
  (RingWalk.lowerCalls d ++ LoadedPath.ownerCalls d.digest d.fields h) ++
    upperRequests h d.digest d.fields pk (LoadedPath.labels d.digest d.fields h)

variable {h : Hash} {s : MachineState} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}
  {p : Pair} {i : Fin 3} {kg sg : Image} {input : ShrincsGolf.Input size .verify}

theorem lower_requests
    (d : Before (initialState (submission kg sg image) .verify input)
      input.2.1 a w i.castSucc s) (r : Order.PairAt s p)
    {next : Pair → Option PublicKey} {qs : Pair → List Query}
    (ok : lower h a w i next p = some input.2.1)
    (cont : ∀ t p, Before (initialState (submission kg sg image) .verify input)
      input.2.1 a w i.succ t → Order.PairAt t p → next p = some input.2.1 →
      FinishCalls h image t (qs p)) :
    FinishCalls h image s (lowerRequests h a w i qs p) := by
  unfold lower dispatch at ok
  unfold lowerRequests
  cases pass : screen w i.castSucc (bits h a i.castSucc p) with
  | none => rw [pass] at ok; cases ok
  | some v =>
    rw [pass] at ok
    let c := children h a w i.castSucc v
    change path h w i c next = some input.2.1 at ok
    unfold path at ok
    obtain ⟨u,atTree,pos,first⟩ := dispatch_calls d r pass
    refine first.finish ?_
    change FinishCalls h image u (PathFull.climbCalls h w i.castSucc c.lf c.tree c.leaf c.sibling ++
      match (PathFull.lower h w i c.lf c.tree c.leaf c.sibling).value with
      | none => []
      | some p' => qs p')
    cases out : (PathFull.lower h w i c.lf c.tree c.leaf c.sibling).value with
    | none => rw [out] at ok; cases ok
    | some q =>
      rw [out] at ok
      obtain ⟨t,f,run⟩ := PathFull.lower_calls atTree.tree pos out
      exact run.finish (cont t q ⟨atTree.toSaved.keep f.mem,f.draw⟩ f.toPairAt ok)

private theorem last_dispatch
    (d : Before (initialState (submission kg sg image) .verify input)
      input.2.1 a w 3 s) (r : Order.PairAt s p)
    (next : Children → Option PublicKey) (qs : Children → List Query)
    (ok : dispatch h a w 3 p next = some input.2.1)
    (cont : ∀ t c, After (initialState (submission kg sg image) .verify input)
      input.2.1 a w 3 t → Children.inputs c t → next c = some input.2.1 →
      FinishCalls h image t (qs c)) :
    FinishCalls h image s (match screen w 3 (bits h a 3 p) with
      | none => [DrawEntry.request a 3 p]
      | some v => layerCalls h a w 3 p v ++ qs (children h a w 3 v)) := by
  unfold dispatch at ok
  cases pass : screen w 3 (bits h a 3 p) with
  | none => rw [pass] at ok; cases ok
  | some v =>
    rw [pass] at ok
    obtain ⟨t,atTree,pos,first⟩ := dispatch_calls d r pass
    exact first.finish (cont t (children h a w 3 v) atTree pos ok)

#print axioms last_dispatch

theorem last_requests
    (d : Before (initialState (submission kg sg image) .verify input)
      input.2.1 a w 3 s) (r : Order.PairAt s p)
    (ok : last h a w input.2.1 p = some input.2.1) :
    FinishCalls h image s (lastRequests h a w input.2.1 p) := by
  refine last_dispatch (h := h) d r
    (fun c => (PathFull.top h w c.lf c.tree c.leaf c.sibling
      (Uniform2752.Digest.layout a).2 input.2.1).value)
    (fun c => PathFull.topCalls h w c.lf c.tree c.leaf c.sibling
      (Uniform2752.Digest.layout a).2 input.2.1) ok ?_
  intro t c atTree pos accepted
  obtain ⟨u,y,metadata,keep⟩ := atTree.metadata
  exact PathFull.top_calls atTree.tree pos atTree.records.fixed.quotient
    (by rw [keep 4384 (by decide) (by decide),metadata.token]) atTree.key accepted

theorem upper_requests
    (d : Before (initialState (submission kg sg image) .verify input)
      input.2.1 a w 0 s) (r : Order.PairAt s p)
    (ok : layers h a w input.2.1 p = some input.2.1) :
    FinishCalls h image s (upperRequests h a w input.2.1 p) := by
  unfold layers at ok
  unfold upperRequests
  refine lower_requests (i := 0) d r ok ?_
  intro _ _ e q h₁
  refine lower_requests (i := 1) e q h₁ ?_
  intro _ _ f b h₂
  exact lower_requests (i := 2) f b h₂ (fun _ _ g y h₃ => last_requests g y h₃)

variable {m : Message} {pk : PublicKey} {d : Decoded h m}

theorem passing_list (pg : Programs size)
    (same : pg .verify (m,pk,d.encode) =
      machinePrograms images2752 .verify (m,pk,d.encode))
    (ok : candidate h d.digest d.fields pk = some pk) :
    queryList h (pg .verify (m,pk,d.encode)) = passing h m pk d := by
  rw [same]
  obtain ⟨t,f,pre⟩ := LoadedPath.through_draw d pk
  have tail := upper_requests (kg := Keygen.Image2752.image) (sg := SignerLog.image)
    (input := (m,pk,d.encode)) (a := d.digest) (w := d.fields)
    (LayerBudget.start f) f.pair ok
  exact FinishCalls.verify (input := (m,pk,d.encode)) (pre.finish tail)

#print axioms lower_requests
#print axioms last_requests
#print axioms upper_requests
#print axioms passing_list
end
end Alias29.U2752.Verifier.Reference
