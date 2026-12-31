import SignLogRetainedTips2752

/-! See SignLogRetainedBatch2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open PathWire (profile observed)
open PathWire.Selected (Offer Opp Tail)
open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (Done)
open Uniform2752.Digest (Accepted pick layout good)
open Uniform2752.GiveUp.Phys.LogCapPrefix
open Verifier.Descriptors (profileIndex)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
attribute [local irreducible] msg Alias29.Contest.SaltWire.index
open Attached.Route (HeadFrame HeadTrail OwnerInputs)
open PathWire (Span)
open Alias29.Images.FieldTree (Node InMerkle)
open Verifier.Reference.Selected (leafWord)
variable {x : Paid} {d w u z a b s t i : MachineState} {y : ℕ}
open Verifier.PathBudget (width start repeats handoff leafIndex treeKind shallow)
open Verifier.Reference.Selected (Rows Table rowPair payloadAt Columns tipPacket Edges Joined)
open Keygen.RootPackets (Pair)
open Attached.Route.HeadTrail (targetState labels)
open Uniform2752.CountScreen hiding row
open Stores.UpperOffer (Tree)
open Stores.UpperOffer.Callback (Completed Back)
variable {r : Retained x d w z s i}
open Attached (Layer lower)
open Attached.Route (Picked depth row)
open Uniform2752.Digest (Place)
open Alias29.U2752.LogHeap.Logical.Traverse (treeNumber stepDirection walkHeader maxDepth_eq)
variable {before out : MachineState} {l : Layer} {m : ℕ}
open Alias29.U2752.LogHeap.Logical (Heap Inputs TipAt tipLeaf tipAnswerH tipWordsH tipHeaderH)
open Attached.Route.LowerCall (Tip)
open Attached.Route.HeadTrail (nonces)
open Verifier.Leaf (Packet)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
variable {I : Inputs} {H : Heap} {P : Packet} {Y : Fin 4 → PairWrite.Ends}
open Alias29.U2752.LogHeap.Logical (leaves source)
open Alias29.U2752.LogHeap.Logical.Traverse (routeBound)
open LowerLeaf (Batch ResultLeaf seedWords)
open LeafMark (endpointAddr)
variable {h : Hash} {g j f k : ℕ} {seed : BitVec 128} {tree : Word}

open LowerLeaf LowerLeaf.All in
theorem selectBatch {n : ℕ} (q : Batch l h seed tree g n s t) (lo : n ≤ j)
    (hi : j < LowerLeaf.size l g) :
    ∃ a b, ResultLeaf l h a b seed tree g j ∧ ∀ k, k < 9 →
      t.getMem (LeafMark.triples (12*g+j) + BitVec.ofNat 64 (8*k)) =
      b.getMem (LeafMark.triples (12*g+j) + BitVec.ofNat 64 (8*k)) := by
  induction q with
  | @last n s t endAt result =>
    have e : j = n := by omega
    subst j
    exact ⟨s,t,result,fun _ _ => rfl⟩
  | @next n s u t more result rest ih =>
    by_cases here : j = n
    · subst j
      refine ⟨s,u,result,?_⟩
      intro k hk
      have a := triple_addr (small_f hi) hk
      have buf := buf_range l
      have f := small_f hi
      exact rest.frame _ (by unfold awayPacket; rw [a]; omega)
        (by unfold awayEnd; rw [a]; omega) (by rw [a]; omega) (fun _ _ => by rw [a]; omega)
    · exact ih (by omega)

theorem groupedLeaf (hf : f < leaves l) :
    f/12 < LowerLeaf.groups l ∧ f%12 < LowerLeaf.size l (f/12) := by
  cases l <;> simp only [leaves,LowerFrames.choose,LowerLeaf.groups,LowerLeaf.size,
    LowerLeaf.count] at hf ⊢ <;> omega

theorem groupedAddress (hf : f < leaves l) (hk : k < 9) :
    source f k = LeafMark.triples (12*(f/12)+f%12) + BitVec.ofNat 64 (8*k) := by
  have small : leaves l ≤ 992 := by cases l <;> decide
  rw [Nat.div_add_mod]
  apply BitVec.eq_of_toNat_eq
  rw [LowerLeaf.All.triple_addr (hf.trans_le small) hk,source,LowerFrames.w,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Builder.result {qs : List Query} (q : Builder h l s t qs)
    (sh : Shared l I t) (hf : f < leaves l) :
    ∃ a b, ResultLeaf l h a b (seedWords s) (s.getReg .x11) (f/12) (f%12) ∧
      ∀ k, k < 9 → I.triple f k =
        b.getMem (LeafMark.triples (12*(f/12)+f%12) + BitVec.ofNat 64 (8*k)) := by
  obtain ⟨u,enter,built⟩ := q.cut
  obtain ⟨hg,hi⟩ := groupedLeaf hf
  obtain ⟨start,finish,_,group,_,_,_,fx,st⟩ := built.cuts _ hg
  obtain ⟨_,_,_,bat⟩ := group.trace
  have key : start.getMem 24 ++ start.getMem 16 = seedWords s := by
    rw [fx 24 (.inl (by decide)),fx 16 (.inl (by decide)),
      enter.mem 24 (by decide) (by decide),enter.mem 16 (by decide) (by decide)]
    rfl
  rw [key,enter.kept .x11 (by decide)] at bat
  obtain ⟨a,b,result,words⟩ := selectBatch bat (Nat.zero_le _) hi
  refine ⟨a,b,result,?_⟩
  intro k hk
  rw [← sh.2.1 f hf k hk,groupedAddress hf hk]
  exact (st.word hi hk).trans (words k hk)

#print axioms selectBatch
#print axioms groupedLeaf
#print axioms groupedAddress
#print axioms Builder.result
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
