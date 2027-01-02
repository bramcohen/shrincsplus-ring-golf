import ReaderPaidTrace2752
import SignLogUpperQueries2752

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (query_word)
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.Attached (Layer lower callPC resultPC pathPC out)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall (Preserved parent parentDigit)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.LowerFrames (count choose)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (query words)
open Alias29.U2752.SignerLog (image)
open Alias29.U2752.SignerLog.Scan.TargetStages (addr stop successPC)
open Alias29.U2752.SignerLog.Scan.TargetStages.Packets
  (w0 w1 tree_row offer_words offer_addr offer_class ht_offer orElse_none orElse_some)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix TreePath)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Entry)
open Alias29.U2752.MaskClasses (row2752 treeAddr kindRow classify_of)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (digit_bound upperDigits)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open Uniform2752.GiveUp.LogRows.Orders.UpperModel (Atom)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber load Loaded)
namespace TipTrace

private theorem low16 (x y : Word) (n : ℕ) (big : 16 ≤ n) :
    (x ||| (y <<< n)).toNat % 65536 = x.toNat % 65536 := by
  have eq : (x ||| (y <<< n)).setWidth 16 = x.setWidth 16 := by
    ext i hi
    have small : i < n := by omega
    simp [BitVec.getElem_setWidth, BitVec.getElem_shiftLeft, small,
      show ¬ n ≤ i by omega, show i < 64 by omega]
  have out := congrArg BitVec.toNat eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at out
  exact out


def Exact (p : Place) (l : Layer) (I : Inputs) (h : Hash) (qs : List Query) : Prop :=
  ∀ q ∈ qs, w0 q % 65536 = 4096 * choose l 0 1 2 + 512 ∨ w0 q % 256 = 4 ∨
    ∃ (j : Fin 1024) (n : Fin 8),
      let f := (Atom.first j n).query (load I) (layerNumber l) p
      f ∈ qs ∧ (q = f ∨ q = (Atom.again j n (h f)).query (load I) (layerNumber l) p)

theorem join {p : Place} {l : Layer} {I : Inputs} {h : Hash} {qs rs : List Query}
    (a : Exact p l I h qs) (b : Exact p l I h rs) : Exact p l I h (qs ++ rs) := by
  intro q mem
  rcases List.mem_append.mp mem with left | right
  · rcases a q left with e | e | ⟨j,n,hf,eq⟩
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr ⟨j,n,List.mem_append.mpr (.inl hf),eq⟩)
  · rcases b q right with e | e | ⟨j,n,hf,eq⟩
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr ⟨j,n,List.mem_append.mpr (.inr hf),eq⟩)

theorem phaseExact (p : Place) (l : Layer) (I : Inputs) (h : Hash)
    (c : Config) (s : MachineState) (loaded : Loaded l I p)
    (real : PhaseReal l I (RootHit l I) c s) :
    Exact p l I h (queries l I h c) := by
  obtain ⟨H,phase,L⟩ := c
  cases phase with
  | tip =>
    obtain ⟨here,pc,seek⟩ := real
    have a := TipAt.of_case here pc seek
    have first := Upper.first_query loaded a
    intro q mem
    refine .inr (.inr ⟨Upper.leaf a,Upper.nonce a,?_,?_⟩)
    · rw [← first,queries,tipCallsH]
      exact List.mem_cons.mpr (.inl rfl)
    · rw [queries,tipCallsH,List.mem_cons] at mem
      rcases mem with rfl | rest
      · exact .inl first
      · right
        rw [← first]
        cases l with
        | ht0 => cases rest
        | ht1 | ht2 =>
          rw [extraH,List.mem_singleton] at rest
          · exact rest.trans (Upper.second_query loaded a _)
          · intro e
            cases e
  | matched li ri =>
    change MatchAt l I H s li ri at real
    intro q mem
    rw [queries,List.mem_singleton] at mem
    subst q
    left
    unfold w0 Attached.Route.LowerCall.TopHash.packet
    rw [query_word 1 le_rfl _ (by decide),pairWord,Attached.Route.LowerCall.LowerFrames.header,
      if_pos real.join,BitVec.or_comm _ (choose l _ _ _),← BitVec.or_assoc,
      low16 _ _ 28 (by decide),low16 _ _ 16 (by decide)]
    cases l <;> rfl
  | _ => intro q mem; cases mem
theorem trailExact {l : Layer} {I : Inputs} {h : Hash} {Inv : Heap → Ledger → Prop}
    (B : Books l Inv) (p : Place) (loaded : Loaded l I p) :
    ∀ (n : ℕ) (c : Config) (s : MachineState),
      taggedReal l I Inv c s →
      (∀ m < n, ((succ l I h)^[m] c).phase ≠ .stopped) →
      Exact p l I h (trail l I h c n)
  | 0, _, _, _, _ => fun _ mem => by cases mem
  | n + 1, c, s, real, early => by
    obtain ⟨u, _, nextReal, _, _, _⟩ :=
      taggedStep l I h Inv c s B real.1 (early 0 (Nat.zero_lt_succ n))
    have smaller : ∀ m < n, ((succ l I h)^[m] (succ l I h c)).phase ≠ .stopped := by
      intro m hm
      rw [← Function.iterate_succ_apply]
      exact early (m + 1) (Nat.succ_lt_succ hm)
    rw [trail]
    exact join (phaseExact p l I h c s loaded real.1.1)
      (trailExact B p loaded n (succ l I h c) u nextReal smaller)


def Callbacks (l : Layer) (s : MachineState) :=
  ∀ t, Preserved s t → w0 (query (parent l) t) % 256 = 4

theorem callback_tag {x : Paid} {d w u s : MachineState} {l : Layer} {y : ℕ}
    (entry : Entry x d w l y u s) : Callbacks l s := by
  intro t fr
  have lim := digit_bound x.p (parentDigit l)
  have tag : (parent l).tag.toNat = 4 + 256 * (parentDigit l).val := by cases l <;> decide
  have small : 4 + 256 * (parentDigit l).val < 2 ^ 12 := by cases l <;> decide
  rw [w0, query, query_word 1 le_rfl _ (by decide), words, BitVec.toNat_or,
    BitVec.toNat_shiftLeft, entry.callbackDigit fr, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), tag]
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt small,Nat.shiftLeft_eq]
  omega

theorem finishExact {p : Place} {l : Layer} {I : Inputs} {H : Heap} {s : MachineState}
    (h : Hash) (loaded : Loaded l I p)
    (at0 : AtSeek l I H s) (cs : Caller l I s) (permit : Callbacks l s)
    (shape : Shape l H none) (one : H.active = 1) (links : Links l H) :
    ∃ tag qs t, FinishRun l I h H s tag qs t ∧ Exact p l I h qs := by
  obtain ⟨n, charge, _⟩ := commonSeek (L := L₀) h (books_true l) at0 trivial shape one links
  let start : Config := ⟨H, .seek, L₀⟩
  let last := (succ l I h)^[n] start
  let qs := trail l I h start n
  have run (a : MachineState) (seek : AtSeek l I H a) (caller : Caller l I a) :
      ∃ t k, SearchSpan l I h last.H qs L₀ last.L a t k :=
    charge.realize (books_true l) trivial shape seek caller
  have cost : SearchCost l H last.H L₀ last.L := charge.cost
  have paidQs : Exact p l I h qs :=
    trailExact (books_true l) p loaded n start s ⟨⟨at0, trivial, shape⟩, by intro e; cases e⟩
      charge.early
  obtain ⟨t, k, r⟩ := run s at0 cs
  by_cases active : last.H.active = 1
  case neg =>
    obtain ⟨v, done⟩ := r.fail cost active
    exact ⟨none,qs,v,done,paidQs⟩
  have hit := r.hit active
  obtain ⟨u, v, j, act⟩ := rootAction h hit r.caller.env r.caller.pos
  let calls := qs ++ [query (parent l) t]
  have ok : Exact p l I h calls := by
    apply join paidQs
    intro q mem
    have eq := List.mem_singleton.mp mem
    subst q
    exact .inr (.inl (permit t r.transfer.frame))
  have lk : Links l last.H := charge.links
  have mine := (pairedTurn p lk hit hit act act (Side.refl l t)).2.1
  cases mode : turn last.H v with
  | done tag =>
    rw [mode] at mine
    exact ⟨tag,calls,v,r.finish cost active act mine,ok⟩
  | more =>
    rw [mode] at mine
    have first := r.repeatAt cost hit act mine
    have nextPermit : Callbacks l v := fun w fr => permit w (first.frame.trans fr)
    obtain ⟨tag,rs,w,tail,paidTail⟩ :=
      finishExact h loaded first.seek first.caller nextPermit hit.shape active lk
    exact ⟨tag,calls ++ rs,w,first.append tail,join ok paidTail⟩
termination_by slots s
decreasing_by exact first.smaller

#print axioms callback_tag
#print axioms finishExact
#print axioms low16
#print axioms join
#print axioms phaseExact
#print axioms trailExact
end TipTrace
end Alias29.U2752.LogHeap.Logical.Traverse
