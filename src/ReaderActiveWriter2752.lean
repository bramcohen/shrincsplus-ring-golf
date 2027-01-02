import ReaderWriterFields2752
import ReaderFirstIssue2752
import ReaderSupply2752

/-! Selecting the writer at an active sign. See ReaderActiveWriter2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open _root_.Alias29.U2752 (size)
open _root_.Alias29.U2752.Verifier.Reference (Decoded candidate)
open _root_.Alias29.U2752.Verifier.Descriptors (profileIndex)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.U2754.DigestP (Point)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab msg chosen)
open Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P (StepsAt PacketsAt event)
open Short2755.Primary.RootGame.Alias29.Event (Ends tables_and_ends)
open Uniform2752.Reader.Program (queryList)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Channel Channel.Live
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
noncomputable section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open _root_.Alias29.U2752.SignerLog (sub)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived TypedSig)
open _root_.Alias29.U2752.Signer.Scan.PathWire.Selected (Offer Tail witness)
open _root_.Alias29.U2752.Signer.Scan.PathWire (observed)
open _root_.Alias29.U2752.Wire (Sig2752 pack)
open Short2755.Primary.RootGame.Alias29.Event (Literals)
open Short2755.Primary.RootGame.Alias29.External.Projection (opening)
open scoped Classical

variable {h : Hash} {sk : SecretKey} {m : Message} {pg : Programs size} {d : Decoded h m}
    {P : Point} {xs : List Answer} {y : Answer} {S : StepsAt P xs y}
    {g : Game _root_.Alias29.Digest.Answer} {r : Starts} {T : DigTab}
    {K : Type} {p : Service size (K × Coord)} {t : Raw size Bool} {x : K × Coord → Label}
    {N : ℕ} {bad Active Fits : ℕ → Prop}

theorem all_active (ag : ∀ i ≤ N, real pg sk h p t i = Run p t x i)
    (avoid : ¬ ∃ i < N, bad i) (fits : ∀ i < N, IsSign p t x i → Fits i)
    (no : ¬ ILaunch pg sk h p t x N bad Active Fits) :
    ∀ i < N, IsSign p t x i → Active i := by
  intro i hi si
  by_contra inactive
  have ex : ∃ j, j < N ∧ IsSign p t x j ∧ ¬ Active j := ⟨i,hi,si,inactive⟩
  obtain ⟨lt,sg,na⟩ := Nat.find_spec ex
  refine no ⟨_,lt,ag _ lt.le,sg,na,?_,?_,fits _ lt sg⟩
  · intro j hj sj
    by_contra c
    exact Nat.find_min ex hj ⟨hj.trans lt,sj,c⟩
  · rintro ⟨j,hj,b⟩
    exact avoid ⟨j,hj.trans lt,b⟩

def Physical (sk : SecretKey) (d : Decoded h m) (S : StepsAt P xs y)
    (v : Option (Signature size)) : Prop :=
  v.isSome = true ∧ ∃ s u row,
    Arrived (initialState sub .sign (sk,m)) h u ∧
    ∃ f : Offer s u (profileIndex d.digest) row h (saltOf d),
      ∀ path, Tail (profileIndex d.digest) row (observed (profileIndex d.digest) row s) u path →
        Literals S d.fields (f.ok.head.attach path)

theorem Physical.writer {v : Option (Signature size)} (f : Physical sk d S v)
    (same : pg .sign (sk,m) = machinePrograms sub .sign (sk,m))
    (ans : evalWithAnswerFn h (pg .sign (sk,m)) = v) :
    ∃ w : Sig2752 (profileIndex d.digest),
      evalWithAnswerFn h (pg .sign (sk,m)) = some (pack w) ∧ (Ends S → Fields d.fields w) := by
  obtain ⟨present,s,u,row,arr,g,cmp⟩ := f
  obtain ⟨path,typed,_,salt,tail⟩ := witness g
  have ok : TypedSig u (profileIndex d.digest) (g.ok.head.attach path) := typed
  refine ⟨_,ok.output arr same (by rw [ans]; exact present),?_⟩
  apply (cmp path tail).fields
  change d.fields.salt.val = g.ok.head.salt.val
  rw [salt,saltOf,ZMod.val_natCast,Nat.mod_eq_of_lt d.fields.salt.isLt]

theorem writer_at (ag : ∀ i ≤ N, real pg sk h p t i = Run p t x i)
    (same : pg .sign (sk,m) = machinePrograms sub .sign (sk,m))
    (active : ∀ i < N, IsSign p t x i → Active i)
    (present : T (saltOf d,m) = some y)
    (law : ∀ i k es rel, i < N → Run p t x i = ((Raw.sign m k,es),rel) → Active i →
      opening (config g) r T m = some (saltOf d,y) →
      Physical sk d S (p.sign es m (PublicRun.visible x (fun j => rel j || p.grant es m j)))) :
    SameOpening pg sk d (Run p t x N).1.2 g r T S := by
  intro v hv chosenAt
  obtain ⟨i,k,es,rel,hi,state,reply,ans,_⟩ :=
    first_issue (p := p) (t := t) (x := x) (N := N) ag hv
  have here := active i hi ⟨m,k,es,rel,state⟩
  have op : opening (config g) r T m = some (saltOf d,y) := by
    simp only [opening,chosenAt,Option.bind_some,present,Option.map_some]
  have f := law i k es rel hi state here op
  rw [reply] at f
  exact f.writer same ans

#print axioms all_active
#print axioms Physical.writer
#print axioms writer_at
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
