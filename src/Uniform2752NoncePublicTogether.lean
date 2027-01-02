import Uniform2752NoncePublicPhase

/-! The exact public list from the first seek through all retries. See ReaderPublicSearch2752. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent Preserved slots)
open Signer.Scan.Stores.UpperOffer (query)
open SignerLog.Scan.TargetStages (permitted)
open SignerLog.Scan.Offers (rootAction)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3200000

variable {p : Place} {l : Layer} {I : Inputs} {h : Hash} {H G : Heap} {L M : Ledger}
  {s t u v b : MachineState} {k : ℕ} {qs rs : List Query}

def PublicOffers (l : Layer) (s : MachineState) :=
  ∀ v, Preserved s v → SearchPublic (query (parent l) v)

theorem PublicList.join (a : PublicList qs) (b : PublicList rs) : PublicList (qs ++ rs) :=
  fun q mem => (List.mem_append.mp mem).elim (a q) (b q)

def PublicTogether (p : Place) (l : Layer) (I : Inputs) (h : Hash) (H : Heap) (s : MachineState) :=
  ∃ tag qs t, ValidTag l I h tag ∧ FinishRun l I h H s tag qs t ∧ heapAllowed p l qs ∧ PublicList qs ∧
    ∀ b, AtSeek l I H b → Caller l I b → Side l s b →
      ∃ v, FinishRun l I h H b tag qs v

theorem togetherPublic {H : Heap} {s : MachineState} (h : Hash) (tree : I.tree.toNat = treeNumber p l)
    (at0 : AtSeek l I H s) (cs : Caller l I s) (permit : OffersAt p l s)
    (pub : PublicOffers l s)
    (shape : Shape l H none) (one : H.active = 1) (links : Links l H) (made : Produced l I H)
    (archive : Archive l I h H) :
    PublicTogether p l I h H s := by
  obtain ⟨n,charge,_⟩ := commonSeek (L := L₀) h (books_true l) at0 trivial shape one links
  let start : Config := ⟨H,.seek,L₀⟩
  let last := (succ l I h)^[n] start
  let qs := trail l I h start n
  have run (a : MachineState) (seek : AtSeek l I H a) (caller : Caller l I a) :
      ∃ t k, SearchSpan l I h last.H qs L₀ last.L a t k :=
    charge.realize (books_true l) trivial shape seek caller
  have cost : SearchCost l H last.H L₀ last.L := charge.cost
  have allow : heapAllowed p l qs := charge.allowed p tree
  have listed : PublicList qs := trailPublic (s := s) (c := start) tree
    ⟨⟨at0,trivial,shape⟩,fun e => by cases e⟩ charge.early
  obtain ⟨t,k,r⟩ := run s at0 cs
  by_cases active : last.H.active = 1
  case neg =>
    obtain ⟨v,done⟩ := r.fail cost active
    refine ⟨none,qs,v,trivial,done,allow,listed,?_⟩
    intro b seek cb _
    obtain ⟨y,i,other⟩ := run b seek cb
    exact other.fail cost active
  have hit := r.hit active
  obtain ⟨u,v,j,act⟩ := rootAction h hit r.caller.env r.caller.pos
  let calls := qs ++ [query (parent l) t]
  have ok : heapAllowed p l calls := by
    apply allowJoin allow
    intro q mem
    have eq := List.mem_singleton.mp mem
    subst q
    exact permit t r.transfer.frame
  have visible : PublicList calls := by
    apply listed.join
    intro q mem
    rw [List.mem_singleton.mp mem]
    exact pub t r.transfer.frame
  have lk : Links l last.H := charge.links
  have mine := (pairedTurn p lk hit hit act act (Side.refl l t)).2.1
  have peer (b : MachineState) (seek : AtSeek l I H b) (cb : Caller l I b) (sd : Side l s b) :
      ∃ y i c z m, SearchSpan l I h last.H qs L₀ last.L b y i ∧
        RootHit l I last.H y ∧ SignerLog.Scan.Offers.RootAction h l y c z m ∧
        query (parent l) t = query (parent l) y ∧ Response l I h c z (turn last.H v) ∧
        (turn last.H v = .more → Side l v z) := by
    obtain ⟨y,i,other⟩ := run b seek cb
    have rh := other.hit active
    obtain ⟨c,z,m,action⟩ := rootAction h rh other.caller.env other.caller.pos
    obtain ⟨eq,_,resp,nextSide⟩ := pairedTurn p lk hit rh act action (r.frame.side other.frame sd)
    exact ⟨y,i,c,z,m,other,rh,action,eq,resp,nextSide⟩
  have built : Produced l I last.H := made.last at0 shape charge
  have saved : Archive l I h last.H := archive.search at0 shape charge.early
  cases mode : turn last.H v with
  | done tag =>
    rw [mode] at mine
    have valid : ValidTag l I h tag := by
      unfold turn at mode
      split_ifs at mode <;> cases mode
      · exact trivial
      · exact ⟨built,saved⟩
    refine ⟨tag,calls,v,valid,r.finish cost active act mine,ok,visible,?_⟩
    intro b seek cb sd
    obtain ⟨y,i,c,z,m,other,rh,action,eq,resp,_⟩ := peer b seek cb sd
    rw [mode] at resp
    unfold calls
    rw [eq]
    exact ⟨z,other.finish cost active action resp⟩
  | more =>
    rw [mode] at mine
    have first := r.repeatAt cost hit act mine
    have nextPermit : OffersAt p l v := fun w fr =>
      permit w (first.frame.trans fr)
    obtain ⟨tag,rs,w,valid,tail,allowTail,pubTail,models⟩ := togetherPublic h tree first.seek first.caller
      nextPermit (fun w fr => pub w (first.frame.trans fr)) hit.shape active lk built saved
    refine ⟨tag,calls ++ rs,w,valid,first.append tail,allowJoin ok allowTail,visible.join pubTail,?_⟩
    intro b seek cb sd
    obtain ⟨y,i,c,z,m,other,rh,action,eq,resp,nextSide⟩ := peer b seek cb sd
    rw [mode] at resp
    have step := other.repeatAt cost rh action resp
    obtain ⟨w',tail'⟩ := models z step.seek step.caller (nextSide mode)
    unfold calls
    rw [eq]
    exact ⟨w',step.append tail'⟩
termination_by slots s
decreasing_by exact first.smaller

#print axioms PublicList.join
#print axioms togetherPublic
end Alias29.U2752.LogHeap.Logical.Traverse

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route.LowerCall (parent Safe Preserved)
open Stores.UpperOffer (words query)
open Alias29.U2752.LogHeap.Logical.Traverse (judgeIndex heapAllowed)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (digit upperDigits digit_bound)
open ShrincsGolfCandidate.S2795.Wire (query_word)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open Alias29.U2752.LogHeap.Logical.Traverse (SearchPublic publicOf)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.DirectGate (offer)

theorem Entry.callbackPublic {x : Paid} {d w u s t : MachineState} {l : Layer} {y : ℕ}
    (entry : Entry x d w l y u s) (fr : Preserved s t) : SearchPublic (query (parent l) t) := by
  refine publicOf (entry.callbackAllowed fr) (offer rfl ?_)
  have lim := digit_bound x.p (parentDigit l)
  have tag : (parent l).tag.toNat = 4 + 256 * (parentDigit l).val := by cases l <;> decide
  have small : 4 + 256 * (parentDigit l).val < 2^12 := by cases l <;> decide
  rw [Packets.w0,query,query_word 1 le_rfl _ (by decide),words,BitVec.toNat_or,
    BitVec.toNat_shiftLeft,entry.callbackDigit fr,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),tag]
  rw [← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt small]
  change (digit x.p (parentDigit l) * 4096 + (4 + 256 * (parentDigit l).val)) % 256 = 4
  omega

#print axioms Entry.callbackPublic
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
