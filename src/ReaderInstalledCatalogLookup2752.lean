import ReaderInstalledCatalog2752

/-! Catalog lookup at the issued key, locality, numeric Matches projection, and owner records.
See docs/reduction/IssuedRecords2752.md, IssuedStage2752.md, and ReaderLookupSupport2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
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
  (Paid ReturnedOffer paidSplit Visit Retained KeptHead Front Launch Held SavedLink
    UpperMarks AlignedUpper)
open _root_.Alias29.U2752.Verifier.Descriptors (profileIndex)
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.Signer.Scan.PathWire (profile observed)
open _root_.Alias29.U2752.Signer.Scan.PathWire.Selected (Opp)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Contest
open Uniform2752.Digest (Place pick)
open Uniform2752.Digest.Payment (held read_pick)
open Uniform2752.GiveUp.Phys (selectPhys_some)
open Uniform2752.CountScreen (newCT)
open Attached.Route.HeadTrail (nonces labels)
open Reveal.Opening (Row record half quarter)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
noncomputable section

namespace Routed

def unanimous {V : Type} [DecidableEq V] (xs : List V) : Option V :=
  match xs with
  | [] => none
  | v :: vs => if ∀ w ∈ vs, w = v then some v else none

theorem unanimous_hit {V : Type} [DecidableEq V] {xs : List V} {v : V}
    (present : v ∈ xs) (agree : ∀ w ∈ xs, w = v) :
    unanimous xs = some v := by
  cases xs with
  | nil => cases present
  | cons a as =>
    have ha : a = v := agree a (List.mem_cons.mpr (.inl rfl))
    subst ha
    unfold unanimous
    rw [if_pos (fun w hw => agree w (List.mem_cons.mpr (.inr hw)))]

theorem Pieces.parts_ext {a b : Pieces}
    (up : a.upper = b.upper)
    (lh : a.half = b.half) (rq : a.quarter = b.quarter)
    (bk : ∀ j, a.bank j (a.cut j) = b.bank j (b.cut j))
    (ring : a.ring = b.ring) (nonce : a.nonce = b.nonce)
    (tip : ∀ j, HT3.value (a.tip j).1 (a.tip j).2 =
      HT3.value (b.tip j).1 (b.tip j).2)
    (path : a.path = b.path) :
    a.parts = b.parts := by
  have pv : a.pathValue = b.pathValue := by
    funext j
    unfold Pieces.pathValue
    rw [path]
  unfold Pieces.parts
  by_cases ha : ∀ j, a.pathValue j < 131 * 2^120
  · have hb : ∀ j, b.pathValue j < 131 * 2^120 := pv ▸ ha
    have hbank : (fun j => (OwnerCodec.bytes (a.bank j (a.cut j))).toNat) =
        (fun j => (OwnerCodec.bytes (b.bank j (b.cut j))).toNat) :=
      funext fun j => congrArg (fun v => (OwnerCodec.bytes v).toNat) (bk j)
    have hleaf : (fun j => HT3.value (a.tip j).1 (a.tip j).2 / newCT j.val) =
        (fun j => HT3.value (b.tip j).1 (b.tip j).2 / newCT j.val) :=
      funext fun j => congrArg (fun v => v / newCT j.val) (tip j)
    have hsib : (⟨a.pathValue,ha⟩ : Opp) = ⟨b.pathValue,hb⟩ := Subtype.ext pv
    rw [dif_pos ha,dif_pos hb]
    apply congrArg some
    simp only [up,lh,rq,ring,nonce,hbank,hleaf,hsib]
  · have hb : ¬ ∀ j, b.pathValue j < 131 * 2^120 := pv ▸ ha
    rw [dif_neg ha,dif_neg hb]

def NumericAt {x : Paid} {d w z s i : MachineState}
    (r : Retained x d w z s i) (v : Values) : Prop :=
  Aligned r v ∧
    ∀ j hj, v.saved j hj = (Signer.PackValue.triple s.mem j).toNat

theorem numeric_sources {x : Paid} {d w z s i : MachineState}
    (r : Retained x d w z s i) (v : Values)
    (out : ReturnedOffer x s i) (ok : NumericAt r v) :
    (v.row x.roots x.p).Sources (ticket x) (profileIndex r.a) r.reads r.o ∧
      SavedLink (v.row x.roots x.p) x.h s :=
  ⟨sources r ok.1,(out.savedIff (v.row x.roots x.p) rfl).mpr ok.2⟩

def OnIssued (w : Trial Empty) (m : Message) (get : Catalog) : Prop :=
  ∀ z, evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z →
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

theorem outputOfIssued {w : Trial Empty} {m : Message}
    {pair : Node × Node} {U₀ : Loc → Lab} {get : Catalog}
    (scan : evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some pair)
    (g : Genuine w.h w.sk U₀) (hit : OnIssued w m get) :
    OutputRows w (table pair w.kept (assemble U₀ (supply get))) m := by
  intro sig outSig kept T run halt buf
  obtain ⟨x,s,i,d,v,u,e,a,c,t,y,r,q,sk,msg,hash,live,keyEq,out,log,here,last,
    head,front,launch,heldAt,foundQ,agree,upper⟩ := hit sig outSig kept T run halt buf
  obtain ⟨part,ok,same,aligned⟩ := agree.project
  have entry : supply get x.p (ticket x) = some part := by
    rw [supply,foundQ]
    exact ok
  have gen : Genuine x.h x.sk U₀ := by rw [hash,sk]; exact g
  obtain ⟨data,found,good,link⟩ :=
    assemble_hit entry out r head log gen aligned (by rw [same]; exact upper)
  have top := x.top
  rw [sk,hash] at top
  have roots : pair = x.roots := Option.some.inj (scan.symm.trans top)
  rw [keyEq,roots]
  exact ⟨data.row x.roots x.p,x,d,v,u,e,a,c,s,t,i,y,r,routed live found,head,
    front,launch,heldAt,x.rootWords,last,halt,here,sources r good,link⟩

theorem issued_locality {w : Trial Empty} {m : Message}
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
    {pk | ∃ z, evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z ∧
      w.kept (w.place m z) ∧
      ∃ T, Arrived (tailEntry w.sk m) w.h T ∧ Issued.Halt im T ∧
        readOutput sub.sizes sub.layout .sign T = z ∧
        ∃ (x : Paid) (s i d v u e a c t : MachineState) (y : ℕ)
            (r : Retained x d v e s i) (q : Pieces),
          x.sk = w.sk ∧ x.m = m ∧ x.h = w.h ∧ w.kept x.p ∧
          issuedKey w m z = ticket x ∧ ReturnedOffer x s i ∧
          LoggedAt x s ∧ Arrived x.entry x.h i ∧ Arrived x.entry x.h T ∧
          KeptHead r ∧ Front x d v y u e a c ∧ Launch x d v ∧ Held a c s t ∧
          get x.p (ticket x) = some q ∧ Matches r q ∧
          (∀ l, AlignedUpper q.upper l (r.pr.first (Attached.lower l))) ∧
          pk = (x.p, ticket x)}
  refine ⟨K,?_,?_⟩
  · intro p k hmem
    obtain ⟨z,outSig,kept,T,_,_,_,x,s,i,d,v,u,e,a,c,t,y,r,q,_,_,_,live,keyEq,
      _,_,_,_,_,_,_,_,foundQ,_,_,pkEq⟩ := hmem
    have ⟨hp,hk⟩ := Prod.mk.inj pkEq
    subst hp
    subst hk
    exact ⟨live,⟨q,foundQ⟩,z,outSig,kept,keyEq⟩
  · intro get' agree
    refine outputOfIssued scan g ?_
    intro z outSig kept T run halt buf
    obtain ⟨x,s,i,d,v,u,e,a,c,t,y,r,q,sk,msg,hash,live,keyEq,out,log,here,last,
      head,front,launch,heldAt,foundQ,mAt,upper⟩ := hit z outSig kept T run halt buf
    have mem : (x.p, ticket x) ∈ K :=
      ⟨z,outSig,kept,T,run,halt,buf,x,s,i,d,v,u,e,a,c,t,y,r,q,sk,msg,hash,live,keyEq,
        out,log,here,last,head,front,launch,heldAt,foundQ,mAt,upper,rfl⟩
    refine ⟨x,s,i,d,v,u,e,a,c,t,y,r,q,sk,msg,hash,live,keyEq,out,log,here,last,
      head,front,launch,heldAt,?_,mAt,upper⟩
    rw [agree x.p (ticket x) mem]
    exact foundQ

def rev36 (j : Fin 36) : Fin 36 := ⟨35 - j.val, by omega⟩

theorem rev36_involutive (j : Fin 36) : rev36 (rev36 j) = j := by
  ext
  simp only [rev36]
  omega

/-- Normalized owner and path projection: opposite half, opposite quarter, active child nonce,
offer answer, winning cuts, tip nonces/labels, and reversed-cursor siblings assemble `Matches`. -/
structure OwnerBridge {x : Paid} {d w z s i : MachineState}
    (r : Retained x d w z s i) (q : Pieces) : Prop where
  oppHalf : q.half = record (tipAt r) (Row.half.sibling (tipAt r) ((tipAt r).getReg .x17))
  oppQuarter : q.quarter = record (tipAt r) (Row.quarter.sibling (tipAt r) (half (tipAt r)))
  activeNonce : q.ring = (tipAt r).getWord32 (quarter (tipAt r) + 48)
  offerAns : q.answer = x.h (Stores.OwnerOffer.query s)
  bankCut : ∀ j, q.bank j (q.cut j) = Reveal.lowerValue (tipAt r)
    (Reveal.atN (0x800000 + 24 * (54 * j.val + q.cut j)))
  tipNonces : ∀ j, q.nonce j = nonces r.pr j
  tipLabels : ∀ j, HT3.value (q.tip j).1 (q.tip j).2 = labels r.pr j
  revSiblings : ∀ j, q.path (rev36 j) = sibling r (rev36 j)

theorem OwnerBridge.matches {x : Paid} {d w z s i : MachineState}
    {r : Retained x d w z s i} {q : Pieces} (b : OwnerBridge r q) : Matches r q :=
  ⟨b.oppHalf,b.oppQuarter,b.offerAns,b.bankCut,b.activeNonce,b.tipNonces,b.tipLabels,
    fun j => by simpa [rev36_involutive] using b.revSiblings (rev36 j)⟩

theorem supply_of_ownerBridge {get : Catalog} {x : Paid} {d w z s i : MachineState}
    {r : Retained x d w z s i} {q : Pieces}
    (found : get x.p (ticket x) = some q) (b : OwnerBridge r q) :
    ∃ part, supply get x.p (ticket x) = some part ∧
      part.upper = q.upper ∧ Aligned r part.values := by
  obtain ⟨part,ok,same,aligned⟩ := b.matches.project
  refine ⟨part,?_,same,aligned⟩
  rw [supply,found]
  exact ok

#print axioms unanimous_hit
#print axioms Pieces.parts_ext
#print axioms numeric_sources
#print axioms outputOfIssued
#print axioms issued_locality
#print axioms rev36_involutive
#print axioms OwnerBridge.matches
#print axioms supply_of_ownerBridge
end Routed
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
