import SignLogLowerReturnRound2752
import SignLogRetainedReach2752

/-! Synchronize every model with one fixed physical execution. Resumption
strictly decreases the physical credit. Each model pays for its own paths. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent Preserved Safe slots)
open Signer.Scan.Stores.UpperOffer (query)
open SignerLog.Scan.TargetStages (addr permitted)
open Alias29.U2752.MaskClasses (row2752)
open SignerLog.Scan.Offers (rootAction screenedRootOffer)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3200000

variable {p : Place} {l : Layer} {I : Inputs} {h : Hash} {H G : Heap} {L M : Ledger}
  {s t u v b : MachineState} {k : ℕ} {qs rs : List Query}

def OffersAt (p : Place) (l : Layer) (s : MachineState) :=
  ∀ v, Preserved s v → permitted (SignerLog.Scan.TargetStages.addr (judgeIndex l) p)
    (query (parent l) v)

inductive Produced (l : Layer) (I : Inputs) : Heap → Prop
  | empty : Produced l I H₀
  | step {c : Config} {s : MachineState} (h : Hash) :
      Produced l I c.H → Live l I c s → c.phase ≠ .stopped → Produced l I (succ l I h c).H

theorem Produced.last {n : ℕ} (made : Produced l I H) (at0 : AtSeek l I H s)
    (shape : Shape l H none) (charge : SeekStop l I h (fun _ _ => True) ⟨H,.seek,L₀⟩ n) :
    Produced l I ((succ l I h)^[n] ⟨H,.seek,L₀⟩).H := by
  let D := detPhases (I := I) (h := h) (Offer := RootHit l I) (books_true l) (fun _ _ x => x)
  have init : D.Real ⟨H,.seek,L₀⟩ s := ⟨⟨at0,trivial,shape⟩,fun e => by cases e⟩
  exact (D.reach (fun c => Produced l I c.H)
    (fun _ _ r nd m => Produced.step h m r nd) (c := ⟨H,.seek,L₀⟩) (s := s)
      init made charge.early n le_rfl).1

def ValidTag (l : Layer) (I : Inputs) (h : Hash) : Option Heap → Prop
  | none => True
  | some G => Produced l I G ∧ Archive l I h G

def Together (p : Place) (l : Layer) (I : Inputs) (h : Hash) (H : Heap) (s : MachineState) :=
  ∃ tag qs t, ValidTag l I h tag ∧ FinishRun l I h H s tag qs t ∧ heapAllowed p l qs ∧
    ∀ b, AtSeek l I H b → Caller l I b → Side l s b →
      ∃ v, FinishRun l I h H b tag qs v

def TogetherWith (p : Place) (l : Layer) (I : Inputs) (h : Hash) (H : Heap) (s : MachineState) (P : Query → Prop) :=
  ∃ tag qs t, ValidTag l I h tag ∧ FinishRun l I h H s tag qs t ∧ heapAllowed p l qs ∧ (∀ q ∈ qs, P q) ∧
    ∀ b, AtSeek l I H b → Caller l I b → Side l s b →
      ∃ v, FinishRun l I h H b tag qs v

/-- One physical offer and the logical heap supplying its operands. -/
structure NativeOffer (l : Layer) (I : Inputs) where
  heap : Heap
  state : MachineState
  hit : RootHit l I heap state

def NativeOffer.packet {l : Layer} {I : Inputs} (offer : NativeOffer l I) : Query :=
  query (parent l) offer.state

/-- The current offer keeps the round's remaining credit. Each earlier
offer consumed one credit. -/
def OfferCreditClock {l : Layer} {I : Inputs} (initial : ℕ) (offers : List (NativeOffer l I)) : Prop :=
  ∀ n o, offers[n]? = some o → slots o.state + n = initial

theorem OfferCreditClock.nil {l : Layer} {I : Inputs} (initial : ℕ) :
    OfferCreditClock (l := l) (I := I) initial [] := by
  intro n o h
  simp at h

theorem OfferCreditClock.cons {l : Layer} {I : Inputs} {initial next : ℕ}
    {o : NativeOffer l I} {remaining : List (NativeOffer l I)}
    (head : slots o.state = initial) (debit : next+1 = initial)
    (tail : OfferCreditClock next remaining) : OfferCreditClock initial (o::remaining) := by
  intro n r read
  cases n with
  | zero =>
    have eq : o = r := Option.some.inj read
    subst r
    simpa using head
  | succ n =>
    have used := tail n r read
    omega

theorem OfferCreditClock.ordinal {l : Layer} {I : Inputs} {initial : ℕ}
    {offers : List (NativeOffer l I)} (clock : OfferCreditClock initial offers)
    {n : ℕ} {o : NativeOffer l I} (read : offers[n]? = some o) :
    initial - slots o.state = n := by
  have charge := clock n o read
  omega

/-- The physical credit at the ECALL determines the zero-based offer index. -/
theorem OfferCreditClock.ecall_ordinal {l : Layer} {I : Inputs} {initial : ℕ}
    {offers : List (NativeOffer l I)} (clock : OfferCreditClock initial offers)
    {n : ℕ} {o : NativeOffer l I} (read : offers[n]? = some o)
    (h : Hash) (env : Signer.Scan.Attached.Route.LowerCall.Environment l o.state)
    (pos : 0 < slots o.state) :
    ∃ u cycles, ShrincsGolfCandidate.M167_2832.Machine.Rv.Steps
        SignerLog.image o.state 40 cycles u ∧
      Alias29.U2752.Issued.QueryAt SignerLog.image o.packet u ∧
      initial - (slots u + 1) = n := by
  obtain ⟨u,cycles,run,ask,credit⟩ :=
    SignerLog.Scan.Offers.root_ecall_credit h o.hit env pos
  exact ⟨u,cycles,run,ask,by rw [credit]; exact clock.ordinal read⟩

/-- The exact native search from the round entry to its offer. -/
structure NativeOfferRound (l : Layer) (I : Inputs) (h : Hash) (H : Heap) where
  start : MachineState
  seek : AtSeek l I H start
  shape : Shape l H none
  n : ℕ
  stop : SeekStop l I h (fun _ _ => True) ⟨H,.seek,L₀⟩ n
  state : MachineState
  hit : RootHit l I ((succ l I h)^[n] ⟨H,.seek,L₀⟩).H state

def NativeOfferRound.offer {l : Layer} {I : Inputs} {h : Hash} {H : Heap}
    (round : NativeOfferRound l I h H) : NativeOffer l I :=
  ⟨((succ l I h)^[round.n] ⟨H,.seek,L₀⟩).H,round.state,round.hit⟩

def NativeOfferRound.reads {l : Layer} {I : Inputs} {h : Hash} {H : Heap}
    (round : NativeOfferRound l I h H) : List Query :=
  trail l I h ⟨H,.seek,L₀⟩ round.n ++ [round.offer.packet]

/-- Separate every offer from its preceding native seek tape, in order. -/
inductive NativeOfferTape (l : Layer) (I : Inputs) (h : Hash) : Heap → List Query → List (NativeOffer l I) → Prop
  | miss {H : Heap} {s : MachineState} {n : ℕ} : AtSeek l I H s → Shape l H none →
      SeekStop l I h (fun _ _ => True) ⟨H,.seek,L₀⟩ n →
      ((succ l I h)^[n] ⟨H,.seek,L₀⟩).H.active ≠ 1 →
      NativeOfferTape l I h H (trail l I h ⟨H,.seek,L₀⟩ n) []
  | final {H : Heap} (round : NativeOfferRound l I h H) :
      NativeOfferTape l I h H round.reads [round.offer]
  | more {H : Heap} (round : NativeOfferRound l I h H) {rs : List Query} {offers : List (NativeOffer l I)} :
      screenedRootOffer l h (round.state.getMem 0x18f0).toNat round.state = false →
      NativeOfferTape l I h round.offer.heap rs offers →
      NativeOfferTape l I h H (round.reads ++ rs) (round.offer :: offers)

/-- Every recursive offer declined, and a successful terminal offer was screened. -/
inductive NativeOfferStatuses (l : Layer) (I : Inputs) (h : Hash) (carry : ℕ) :
    Option Heap → List (NativeOffer l I) → Prop
  | miss : NativeOfferStatuses l I h carry none []
  | terminalMiss (o : NativeOffer l I) : NativeOfferStatuses l I h carry none [o]
  | terminalPass (o : NativeOffer l I) (G : Heap) : screenedRootOffer l h carry o.state = true →
      NativeOfferStatuses l I h carry (some G) [o]
  | resume (o : NativeOffer l I) {tag : Option Heap} {tail : List (NativeOffer l I)} :
      screenedRootOffer l h carry o.state = false → NativeOfferStatuses l I h carry tag tail →
      NativeOfferStatuses l I h carry tag (o :: tail)

def TogetherWithOffers (p : Place) (l : Layer) (I : Inputs) (h : Hash) (H : Heap) (s : MachineState)
    (P : Query → Prop) :=
  ∃ tag qs t offers, ValidTag l I h tag ∧ FinishRun l I h H s tag qs t ∧ heapAllowed p l qs ∧
    (∀ q ∈ qs, P q) ∧ NativeOfferTape l I h H qs offers ∧
    ∀ b, AtSeek l I H b → Caller l I b → Side l s b →
      ∃ v, FinishRun l I h H b tag qs v

def TogetherWithJudgedOffers (p : Place) (l : Layer) (I : Inputs) (h : Hash) (H : Heap) (s : MachineState)
    (P : Query → Prop) :=
  ∃ tag qs t offers, ValidTag l I h tag ∧ FinishRun l I h H s tag qs t ∧ heapAllowed p l qs ∧
    (∀ q ∈ qs, P q) ∧ NativeOfferTape l I h H qs offers ∧
    NativeOfferStatuses l I h (s.getMem 0x18f0).toNat tag offers ∧
    (∀ o ∈ offers, Preserved s o.state) ∧
    offers.length ≤ slots s ∧ OfferCreditClock (slots s) offers ∧
    ∀ b, AtSeek l I H b → Caller l I b → Side l s b →
      ∃ v, FinishRun l I h H b tag qs v

theorem allowJoin (a : heapAllowed p l qs) (b : heapAllowed p l rs) :
    heapAllowed p l (qs ++ rs) := by
  intro q mem
  exact (List.mem_append.mp mem).elim (a q) (b q)

theorem SearchSpan.hit (r : SearchSpan l I h G qs L M s t k) (one : G.active = 1) :
    RootHit l I G t := by
  rcases r.result with ⟨_,_,ne⟩|hit
  · exact (ne one).elim
  · exact hit

theorem together_with_judged_offers {P : Query → Prop} {H : Heap} {s : MachineState} (h : Hash) (tree : I.tree.toNat = treeNumber p l)
    (at0 : AtSeek l I H s) (cs : Caller l I s) (permit : OffersAt p l s)
    (shape : Shape l H none) (one : H.active = 1) (links : Links l H) (made : Produced l I H)
    (archive : Archive l I h H)
    (fromRow : ∀ q, row2752 q = some (addr (judgeIndex l) p) → P q)
    (callback : ∀ t, Preserved s t → P (query (parent l) t)) :
    TogetherWithJudgedOffers p l I h H s P := by
  obtain ⟨n,charge,_⟩ := commonSeek (L := L₀) h (books_true l) at0 trivial shape one links
  let start : Config := ⟨H,.seek,L₀⟩
  let last := (succ l I h)^[n] start
  let qs := trail l I h start n
  have run (a : MachineState) (seek : AtSeek l I H a) (caller : Caller l I a) :
      ∃ t k, SearchSpan l I h last.H qs L₀ last.L a t k :=
    charge.realize (books_true l) trivial shape seek caller
  have cost : SearchCost l H last.H L₀ last.L := charge.cost
  have labels := charge.rows p tree
  have allow : heapAllowed p l qs := labels.allowed
  have classified : ∀ q ∈ qs, P q := fun q hq => fromRow q (labels q hq).2
  obtain ⟨t,k,r⟩ := run s at0 cs
  by_cases active : last.H.active = 1
  case neg =>
    obtain ⟨v,done⟩ := r.fail cost active
    refine ⟨none,qs,v,[],trivial,done,allow,classified,.miss at0 shape charge active,.miss,
      by intro o mem; cases mem,Nat.zero_le _,OfferCreditClock.nil _,?_⟩
    intro b seek cb _
    obtain ⟨y,i,other⟩ := run b seek cb
    exact other.fail cost active
  have hit := r.hit active
  obtain ⟨u,v,j,act⟩ := rootAction h hit r.caller.env r.caller.pos
  let round : NativeOfferRound l I h H := ⟨s,at0,shape,n,charge,t,hit⟩
  have carry : (t.getMem 0x18f0).toNat = (s.getMem 0x18f0).toNat :=
    congrArg BitVec.toNat (r.transfer.frame _ (by unfold Safe; decide))
  let calls := qs ++ [query (parent l) t]
  have ok : heapAllowed p l calls := by
    apply allowJoin allow
    intro q mem
    have eq := List.mem_singleton.mp mem
    subst q
    exact permit t r.transfer.frame
  have carryClass : ∀ q ∈ calls, P q := by
    intro q mem
    rcases List.mem_append.mp mem with found | offered
    · exact classified q found
    · rw [List.mem_singleton.mp offered]
      exact callback t r.transfer.frame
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
    have judges : NativeOfferStatuses l I h (s.getMem 0x18f0).toNat tag [round.offer] := by
      cases tag with
      | none => exact .terminalMiss round.offer
      | some G => exact .terminalPass round.offer G (act.selected_screened_true mine.1.one carry)
    have frames : ∀ o ∈ [round.offer], Preserved s o.state := by
      intro o mem
      rw [List.mem_singleton.mp mem]
      exact r.transfer.frame
    have clock : OfferCreditClock (slots s) [round.offer] := by
      have debit : slots s-1+1 = slots s := by have := cs.pos; omega
      exact OfferCreditClock.cons r.transfer.slots_eq debit (OfferCreditClock.nil _)
    refine ⟨tag,calls,v,[round.offer],valid,r.finish cost active act mine,ok,carryClass,.final round,judges,frames,
      cs.pos,clock,?_⟩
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
    obtain ⟨tag,rs,w,offers,valid,tail,allowTail,tailClass,receipts,judges,tailFrames,tailCredit,tailClock,models⟩ :=
      together_with_judged_offers h tree first.seek first.caller
      nextPermit hit.shape active lk built saved fromRow
      (fun t fr => callback t (first.frame.trans fr))
    have carryV : (v.getMem 0x18f0).toNat = (s.getMem 0x18f0).toNat :=
      congrArg BitVec.toNat (first.frame _ (by unfold Safe; decide))
    rw [carryV] at judges
    have frames : ∀ o ∈ round.offer :: offers, Preserved s o.state := by
      intro o mem
      rcases List.mem_cons.mp mem with rfl | earlier
      · exact r.transfer.frame
      · exact first.frame.trans (tailFrames o earlier)
    have credit : (round.offer :: offers).length ≤ slots s := by
      simp only [List.length_cons]
      have debit := first.smaller
      omega
    refine ⟨tag,calls ++ rs,w,round.offer :: offers,valid,first.append tail,allowJoin ok allowTail,
      fun q mem => (List.mem_append.mp mem).elim (carryClass q) (tailClass q),
      .more round (act.resume_screened_false mine rfl) receipts,
      .resume round.offer (act.resume_screened_false mine carry) judges,frames,credit,
      OfferCreditClock.cons r.transfer.slots_eq first.debit tailClock,?_⟩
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

theorem together_with_offers {P : Query → Prop} {H : Heap} {s : MachineState} (h : Hash)
    (tree : I.tree.toNat = treeNumber p l) (at0 : AtSeek l I H s) (cs : Caller l I s)
    (permit : OffersAt p l s) (shape : Shape l H none) (one : H.active = 1) (links : Links l H)
    (made : Produced l I H) (archive : Archive l I h H)
    (fromRow : ∀ q, row2752 q = some (addr (judgeIndex l) p) → P q)
    (callback : ∀ t, Preserved s t → P (query (parent l) t)) :
    TogetherWithOffers p l I h H s P := by
  obtain ⟨tag,qs,t,offers,valid,run,allowed,classified,receipts,_,_,_,models⟩ :=
    together_with_judged_offers h tree at0 cs permit shape one links made archive fromRow callback
  exact ⟨tag,qs,t,offers,valid,run,allowed,classified,receipts,models⟩

theorem together_with {P : Query → Prop} {H : Heap} {s : MachineState} (h : Hash) (tree : I.tree.toNat = treeNumber p l)
    (at0 : AtSeek l I H s) (cs : Caller l I s) (permit : OffersAt p l s)
    (shape : Shape l H none) (one : H.active = 1) (links : Links l H) (made : Produced l I H)
    (archive : Archive l I h H)
    (fromRow : ∀ q, row2752 q = some (addr (judgeIndex l) p) → P q)
    (callback : ∀ t, Preserved s t → P (query (parent l) t)) :
    TogetherWith p l I h H s P := by
  obtain ⟨tag,qs,t,_,valid,run,allowed,classified,_,models⟩ :=
    together_with_offers h tree at0 cs permit shape one links made archive fromRow callback
  exact ⟨tag,qs,t,valid,run,allowed,classified,models⟩

theorem together {H : Heap} {s : MachineState} (h : Hash) (tree : I.tree.toNat = treeNumber p l)
    (at0 : AtSeek l I H s) (cs : Caller l I s) (permit : OffersAt p l s)
    (shape : Shape l H none) (one : H.active = 1) (links : Links l H) (made : Produced l I H)
    (archive : Archive l I h H) :
    Together p l I h H s := by
  obtain ⟨tag,qs,t,valid,run,allowed,_,peer⟩ := together_with (P := fun _ => True)
    h tree at0 cs permit shape one links made archive (fun _ _ => trivial) (fun _ _ => trivial)
  exact ⟨tag,qs,t,valid,run,allowed,peer⟩

#print axioms Produced.last
#print axioms allowJoin
#print axioms SearchSpan.hit
#print axioms ValidTag
#print axioms Together
#print axioms together_with_judged_offers
#print axioms together_with_offers
#print axioms together_with
#print axioms together
end Alias29.U2752.LogHeap.Logical.Traverse
