import SignLogRetainedExports2752

/-! See SignLogRetainedEnds2752.md and SignLogRetainedExactEnds2752.md. -/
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
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerLeaf (chains digits leaf_entry via_agree CAgree)
variable {ys : PairWrite.Ends}

def join129 (a b c : BitVec 64) : BitVec 129 := (c.setWidth 1 ++ b) ++ a

theorem joinRead (a b c : BitVec 64) (hc : c.toNat < 2) :
    a = (join129 a b c).extractLsb' 0 64 ∧
    b = (join129 a b c).extractLsb' 64 64 ∧
    c = BitVec.ofNat 64 (if (join129 a b c).getLsbD 128 then 1 else 0) := by
  have cc : c = 0 ∨ c = 1 := by
    have : c.toNat = 0 ∨ c.toNat = 1 := by omega
    rcases this with e|e
    · exact Or.inl (BitVec.eq_of_toNat_eq e)
    · exact Or.inr (BitVec.eq_of_toNat_eq e)
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [join129,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,Nat.zero_add,
      if_true,hi,decide_true,Bool.true_and]
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [join129,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,
      show ¬64+i < 64 by omega,Nat.add_sub_cancel_left,hi,decide_true,Bool.true_and,if_false,if_true]
  · rcases cc with rfl|rfl <;> simp only [join129,BitVec.getLsbD_append] <;> rfl

def tableAt (v : MachineState) : PairWrite.Ends := fun d =>
  join129 (v.getMem (endpointAddr d)) (v.getMem (endpointAddr d + 8))
    (v.getMem (endpointAddr d + 16))

def ActiveEnds (l : Layer) (v : MachineState) (ys : PairWrite.Ends) : Prop :=
  ∀ d, d < chains l → EndRead v d (ys d)

theorem ActiveEnds.last {v : MachineState} (all : ActiveEnds l v ys) : LastEnds l v ys := by
  have bound : Verifier.Leaf.first (wireIndex l) + 2 < chains l := by cases l <;> decide
  exact ⟨all _ (by omega),all _ (by omega),all _ bound⟩

theorem tableTransfer {v w : MachineState} (eq : LowerLeaf.Ends (chains l) w v)
    (flags : ∀ d, d < chains l → (v.getMem (endpointAddr d + 16)).toNat < 2) :
    ActiveEnds l w (tableAt v) := by
  intro d hd
  obtain ⟨lo,mid,hi⟩ := joinRead (v.getMem (endpointAddr d))
    (v.getMem (endpointAddr d + 8)) _ (flags d hd)
  have e := eq d hd 0 (by decide)
  rw [BitVec.add_zero] at e
  exact ⟨e.trans lo,(eq d hd 8 (by decide)).trans mid,(eq d hd 16 (by decide)).trans hi⟩

def CommonEnds (l : Layer) (h : Hash) (seed : BitVec 128) (tree : Word)
    (g j : ℕ) (ys : PairWrite.Ends) : Prop :=
  ∀ a b, ResultLeaf l h a b seed tree g j →
    ∀ u v, Steps Signer.image a 5 5 u → u.mem = a.mem →
    LowerLeaf.AtChain l u (LowerLeaf.difference l a) (digits l g) 0 →
    LowerLeaf.Via l h (LowerLeaf.difference l a) (digits l g) 0 u v →
    ActiveEnds l v ys

theorem commonTable (base : ResultLeaf l h s t seed tree g j) :
    ∃ ys, CommonEnds l h seed tree g j ys := by
  obtain ⟨u,v,st,mem,ac,via,_⟩ := base.trace
  refine ⟨tableAt v,?_⟩
  intro a b other u' v' st' mem' ac' via'
  have e := base.enter
  have e' := other.enter
  have rg := leaf_entry e.pc st
  have rg' := leaf_entry e'.pc st'
  have hn : digits l g ≤ 25 := by
    have : LowerLeaf.size l g ≤ 12 := by unfold LowerLeaf.size; omega
    unfold digits
    omega
  have wd (a u : MachineState) (m : u.mem = a.mem) : LeafPoly.words u = LeafPoly.words a := by
    unfold LeafPoly.words MachineState.getMem
    rw [m]
  have init : CAgree (digits l g) 0 u' u := by
    refine ⟨?_,?_,?_,?_,fun _ he => absurd he (Nat.not_lt_zero _)⟩
    · intro k hk
      rw [wd a u' mem',wd s u mem,e'.values k hk,e.values k hk]
    · rw [rg' _ (by decide),rg _ (by decide),e'.leaf,e.leaf]
    · rw [rg' _ (by decide),rg _ (by decide),e'.offset,e.offset]
    · have m : u.getMem 0x2008 = s.getMem 0x2008 := by unfold MachineState.getMem; rw [mem]
      have m' : u'.getMem 0x2008 = a.getMem 0x2008 := by unfold MachineState.getMem; rw [mem']
      rw [m',m,e'.index,e.index]
  exact tableTransfer (via_agree via' hn via ac' ac init).ends
    (fun d hd => via.bit d (Nat.zero_le _) hd)

#print axioms join129
#print axioms tableAt
#print axioms ActiveEnds
#print axioms CommonEnds

#print axioms joinRead
#print axioms ActiveEnds.last
#print axioms tableTransfer
#print axioms commonTable
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
