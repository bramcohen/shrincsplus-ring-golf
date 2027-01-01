import ReaderInstalledCatalog2752

/-! Entry 60 (census 8.2.5): locality of an issued catalog witness.
See docs/reduction/IssuedStage2752.md and ReaderLookupSupport2752 §8. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Routed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (Trial size programs PanelData)
open Channel Channel.Live
open ReaderService (TicketRow Panel)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog (sub)
open _root_.Alias29.U2752.LogCap (tailEntry)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid ReturnedOffer paidSplit Visit paidSplitForward Retained KeptHead AlignedUpper Front Launch Held)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (S)
open _root_.Alias29.U2752.SignerLog.Reader.Replay (Passed Witness PickedOrders picked_at WinningOrder)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Contest
open Uniform2752.Digest (Place pick)
open Uniform2752.Digest.Payment (held read_pick)
open Uniform2752.GiveUp.Phys (selectPhys_some)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
noncomputable section

def OnIssued (w : Trial Empty) (m : Message) (get : Catalog) : Prop :=
  ∀ z, evalWithAnswerFn w.h (programs .sign (w.sk, m)) = some z →
    w.kept (w.place m z) →
    ∀ T, Arrived (tailEntry w.sk m) w.h T → Issued.Halt im T →
      readOutput sub.sizes sub.layout .sign T = z →
      ∃ (x : Paid) (s i d v u e a c t : MachineState) (y : ℕ)
          (r : Retained x d v e s i) (q : Pieces),
        x.sk = w.sk ∧ x.m = m ∧ x.h = w.h ∧ w.kept x.p ∧
        issuedKey w m z = ticket x ∧ ReturnedOffer x s i ∧
        LoggedAt x s ∧ Arrived x.entry x.h i ∧ Arrived x.entry x.h T ∧
        KeptHead r ∧ Front x d v y u e a c ∧ Launch x d v ∧ Held a c s t ∧
        get x.p (ticket x) = some q ∧ Matches r q ∧
        ∀ l, AlignedUpper q.upper l (r.pr.first (Attached.lower l))

theorem Ready2752.IssuedLocality.checked
    {w : Trial Empty} {m : Message}
    {pair : Node × Node} {U₀ : Loc → Lab} {get : Catalog}
    (scan : evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some pair)
    (g : Genuine w.h w.sk U₀) (hit : OnIssued w m get) :
    ∃ K : Set (Uniform2752.Digest.Place × TicketRow.Key),
      (∀ p k, (p,k) ∈ K → w.kept p ∧ (∃ q, get p k = some q) ∧
        ∃ z, evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z ∧
          w.kept (w.place m z) ∧ issuedKey w m z = k) ∧
      ∀ get' : Catalog, (∀ p k, (p,k) ∈ K → get' p k = get p k) →
        OutputRows w (table pair w.kept (assemble U₀ (supply get'))) m := by
  let K : Set (Uniform2752.Digest.Place × TicketRow.Key) :=
    {pk | ∃ z, evalWithAnswerFn w.h (programs .sign (w.sk, m)) = some z ∧
      w.kept (w.place m z) ∧
      ∃ T, Arrived (tailEntry w.sk m) w.h T ∧ Issued.Halt im T ∧
        readOutput sub.sizes sub.layout .sign T = z ∧
        ∃ (x : Paid) (s i d v u e a c t : MachineState) (y : ℕ)
          (r : Retained x d v e s i) (q : Pieces),
          pk = (x.p, ticket x) ∧
          x.sk = w.sk ∧ x.m = m ∧ x.h = w.h ∧ w.kept x.p ∧
          issuedKey w m z = ticket x ∧ ReturnedOffer x s i ∧
          LoggedAt x s ∧ Arrived x.entry x.h i ∧ Arrived x.entry x.h T ∧
          KeptHead r ∧ Front x d v y u e a c ∧ Launch x d v ∧ Held a c s t ∧
          get x.p (ticket x) = some q ∧ Matches r q ∧
          ∀ l, AlignedUpper q.upper l (r.pr.first (Attached.lower l))}
  refine ⟨K, ?_, ?_⟩
  · intro p k hmem
    obtain ⟨z, hz, hkept, T, _, _, _, x, s, i, d, v, u, e, a, c, t, y, r, q,
      hpk, _, _, _, live, keyEq, _, _, _, _, _, _, _, _, hget, _, _⟩ := hmem
    cases hpk
    exact ⟨live, ⟨q, hget⟩, ⟨z, hz, hkept, keyEq⟩⟩
  · intro get' hagree sig hsig kept T run halt buf
    obtain ⟨x, s, i, d, v, u, e, a, c, t, y, r, q,
      sk, msg, hash, live, keyEq, out, log, here, last,
      head, f, l, k_held, hget, agree, upper⟩ := hit sig hsig kept T run halt buf
    have hmem : (x.p, ticket x) ∈ K :=
      ⟨sig, hsig, kept, T, run, halt, buf, x, s, i, d, v, u, e, a, c, t, y, r, q,
        rfl, sk, msg, hash, live, keyEq, out, log, here, last,
        head, f, l, k_held, hget, agree, upper⟩
    have hget' : get' x.p (ticket x) = some q := (hagree x.p (ticket x) hmem).trans hget
    obtain ⟨part, ok, same, aligned⟩ := agree.project
    have entry : supply get' x.p (ticket x) = some part := by
      rw [supply, hget']
      exact ok
    have gen : Genuine x.h x.sk U₀ := by rw [hash, sk]; exact g
    obtain ⟨data, found, good, link⟩ :=
      assemble_hit entry out r head log gen aligned (by rw [same]; exact upper)
    have top := x.top
    rw [sk, hash] at top
    have roots : pair = x.roots := Option.some.inj (scan.symm.trans top)
    rw [keyEq, roots]
    exact ⟨data.row x.roots x.p, x, d, v, u, e, a, c, s, t, i, y, r,
      routed live found, head, f, l, k_held, x.rootWords, last, halt, here, sources r good, link⟩

#print axioms Ready2752.IssuedLocality.checked
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Routed
