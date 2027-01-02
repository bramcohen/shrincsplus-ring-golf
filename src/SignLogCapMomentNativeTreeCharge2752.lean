import SignLogCapMomentRootOfferPayloads2752
import SignLogHeapTraceBound2752
import SignLogCapMomentScreenedOfferClock2752

/-! Query accounting by exact installed record growth.
See docs/reduction/SharedNativeTreeCharges2752.md. -/

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.Offers (screenedRootOffer)
open LowerFrames (count)
open Finset
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

def tipQueryCount : Layer → ℕ
  | .ht0 => 1
  | .ht1 | .ht2 => 2

def frameQueryWeight (l : Layer) (j : ℕ) : ℕ :=
  if count l / 2 ≤ j then tipQueryCount l else 1

def storedQueryCount (l : Layer) (H : Heap) : ℕ :=
  ∑ j ∈ Finset.Ico 2 (count l), frameQueryWeight l j * (H.frame j).recs.length

theorem storedQueryCount_empty (l : Layer) : storedQueryCount l H₀ = 0 := by
  simp [storedQueryCount,H₀]

private theorem stored_count_same {l : Layer} {H G : Heap}
    (same : ∀ j, (G.frame j).recs.length = (H.frame j).recs.length) :
    storedQueryCount l G = storedQueryCount l H := by
  unfold storedQueryCount
  exact Finset.sum_congr rfl (fun j _ => by rw [same])

private theorem stored_count_insert {l : Layer} {H G : Heap} {j : ℕ}
    (range : 2 ≤ j ∧ j < count l)
    (insert : (G.frame j).recs.length = (H.frame j).recs.length + 1)
    (others : ∀ k, k ≠ j → (G.frame k).recs.length = (H.frame k).recs.length) :
    storedQueryCount l G = storedQueryCount l H + frameQueryWeight l j := by
  have mem : j ∈ Finset.Ico 2 (count l) := Finset.mem_Ico.mpr range
  have eq : ∑ k ∈ (Finset.Ico 2 (count l)).erase j, frameQueryWeight l k * (G.frame k).recs.length =
      ∑ k ∈ (Finset.Ico 2 (count l)).erase j, frameQueryWeight l k * (H.frame k).recs.length :=
    Finset.sum_congr rfl (fun k hk => by rw [others k (Finset.mem_erase.mp hk).1])
  unfold storedQueryCount
  rw [← Finset.add_sum_erase _ _ mem,← Finset.add_sum_erase _ _ mem,insert,Nat.mul_add,Nat.mul_one,eq]
  omega

private theorem stored_count_row {l : Layer} {H : Heap} {c : ℕ} {L : Ledger} :
    storedQueryCount l (rowNext l H c L).H = storedQueryCount l H := by
  apply stored_count_same
  intro j
  unfold rowNext
  split
  · rw [Heap.advanced,restate_recs]
  · rw [Heap.cursored,restate_recs]

private theorem stored_count_root {l : Layer} {H : Heap} {L : Ledger} :
    storedQueryCount l (rootNext l H L).H = storedQueryCount l H := by
  apply stored_count_same
  intro j
  unfold rootNext
  split
  · rw [Heap.advanced,restate_recs]
  · rw [Heap.cursored,restate_recs]

/-- A realized phase either stores all its charged requests or ends at a refused join. -/
theorem native_tree_step_charge {l : Layer} {I : Inputs} {h : Hash}
    {Offer : Heap → MachineState → Prop} {c : Config} {s : MachineState}
    (real : PhaseReal l I Offer c s) :
    storedQueryCount l c.H + (queries l I h c).length = storedQueryCount l (succ l I h c).H ∨
      ((queries l I h c).length = 1 ∧ (succ l I h c).H = c.H ∧
        (succ l I h c).phase = .stopped ∧ (succ l I h c).H.active ≠ 1) := by
  obtain ⟨H,phase,L⟩ := c
  cases phase with
  | seek =>
    left
    change storedQueryCount l H + 0 = storedQueryCount l (seekNext l H L).H
    unfold seekNext
    split <;> rfl
  | tip =>
    left
    have tip := TipAt.of_case real.1 real.2.1 real.2.2
    have lower : 2 ≤ H.active := by
      have := tip.tip
      have := count_four l
      omega
    have charge := stored_count_insert (l := l) (H := H)
      (G := H.tipped l (tipAnswerH l I h H)
        (firstTwin H.top.recs ((tipAnswerH l I h H).extractLsb' 0 64)
          (Signer.Scan.Attached.Route.LowerCall.Tip.high l (tipAnswerH l I h H))))
      ⟨lower,real.1.active.2⟩
      (by simp only [Heap.tipped,Function.update_self]; exact tipFrame_length l H _ _)
      (fun j away => by simp only [Heap.tipped,Function.update_apply,if_neg away])
    change storedQueryCount l H + (tipCallsH l I h H).length = _
    have exactLength : (tipCallsH l I h H).length = tipQueryCount l := by cases l <;> rfl
    have weight : frameQueryWeight l H.active = tipQueryCount l := if_pos tip.tip
    rw [exactLength,← weight]
    exact charge.symm
  | row =>
    left
    change storedQueryCount l H + 0 = _
    rw [Nat.add_zero,succ_row]
    split
    · exact stored_count_row.symm
    · exact stored_count_root.symm
  | matched li ri =>
    have atJoin : MatchAt l I H s li ri := real
    let v := h (pairQuery l I H li ri)
    have weight : frameQueryWeight l H.active = 1 := by
      rw [frameQueryWeight,if_neg (Nat.not_le_of_lt atJoin.join)]
    rw [succ_matched]
    change storedQueryCount l H + 1 = storedQueryCount l (matchedNext l I h H li ri L).H ∨ _
    unfold matchedNext
    split
    · left
      have charge := stored_count_insert (l := l) (H := H)
        (G := H.matched l li ri v (firstTwin H.top.recs (v.extractLsb' 0 64) (TopHash.high v)))
        ⟨atJoin.deep,atJoin.here.active.2⟩
        (by simp only [Heap.matched,Function.update_self]; exact matchedFrame_length l H _ _ _ _)
        (fun j away => by simp only [Heap.matched,Function.update_apply,if_neg away])
      rw [weight] at charge
      exact charge.symm
    · split
      · left
        have charge := stored_count_insert (l := l) (H := H) (G := H.appended l li ri v)
          ⟨atJoin.deep,atJoin.here.active.2⟩ (by rw [appended_frame_self,appended_len]; rfl)
          (fun j away => by rw [appended_frame_other H away])
        rw [weight] at charge
        exact charge.symm
      · right
        refine ⟨rfl,rfl,rfl,?_⟩
        have := atJoin.deep
        omega
  | resume n =>
    left
    change storedQueryCount l H + 0 = _
    rw [Nat.add_zero,succ_resume]
    split
    · exact stored_count_row.symm
    · exact stored_count_root.symm
  | stopped => exact .inl rfl

/-- Before its first stop the native seek has at most one request without a stored record. -/
theorem native_tree_trail_charge {l : Layer} {I : Inputs} {h : Hash}
    {Offer : Heap → MachineState → Prop} {c : Config} {n : ℕ}
    (real : ∀ k < n, ∃ s, PhaseReal l I Offer ((succ l I h)^[k] c) s)
    (early : ∀ k < n, ((succ l I h)^[k] c).phase ≠ .stopped) :
    ∃ extra : ℕ, storedQueryCount l c.H + (trail l I h c n).length =
        storedQueryCount l ((succ l I h)^[n] c).H + extra ∧
      (extra = 0 ∨ (extra = 1 ∧ ((succ l I h)^[n] c).phase = .stopped ∧
        ((succ l I h)^[n] c).H.active ≠ 1)) := by
  induction n with
  | zero => exact ⟨0,rfl,.inl rfl⟩
  | succ n ih =>
    obtain ⟨extra,eq,extraCase⟩ := ih
      (fun k hk => real k (Nat.lt_succ_of_lt hk)) (fun k hk => early k (Nat.lt_succ_of_lt hk))
    have still := early n (Nat.lt_succ_self _)
    have zero : extra = 0 := extraCase.elim id (fun stop => (still stop.2.1).elim)
    rw [zero,Nat.add_zero] at eq
    obtain ⟨s,view⟩ := real n (Nat.lt_succ_self _)
    rw [trail_succ,List.length_append,Function.iterate_succ_apply']
    rcases native_tree_step_charge view with step | ⟨length,same,stopped,away⟩
    · exact ⟨0,by omega,.inl rfl⟩
    · exact ⟨1,by rw [same,length]; omega,.inr ⟨rfl,stopped,away⟩⟩

theorem SeekStop.native_tree_charge {l : Layer} {I : Inputs} {h : Hash} {H : Heap} {L : Ledger}
    {s : MachineState} {n : ℕ} (at0 : AtSeek l I H s) (shape : Shape l H none)
    (stop : SeekStop l I h (fun _ _ => True) ⟨H,.seek,L⟩ n) :
    ∃ extra : ℕ, storedQueryCount l H + (trail l I h ⟨H,.seek,L⟩ n).length =
      storedQueryCount l ((succ l I h)^[n] ⟨H,.seek,L⟩).H + extra ∧
      (extra = 0 ∨ (extra = 1 ∧ ((succ l I h)^[n] ⟨H,.seek,L⟩).H.active ≠ 1)) := by
  let c : Config := ⟨H,.seek,L⟩
  let P := detPhases (I := I) (h := h) (Offer := RootHit l I) (books_true l) (fun _ _ x => x)
  have init : P.Real c s := ⟨⟨at0,trivial,shape⟩,fun no => by cases no⟩
  have reads (k : ℕ) (hk : k < n) : ∃ t, PhaseReal l I (RootHit l I) ((succ l I h)^[k] c) t := by
    obtain ⟨t,seen⟩ := (P.reach (fun _ => True) (fun _ _ _ _ _ => trivial) init trivial stop.early k hk.le).2
    exact ⟨t,seen.1.1⟩
  obtain ⟨extra,eq,bad⟩ := native_tree_trail_charge reads stop.early
  exact ⟨extra,eq,bad.elim Or.inl (fun h => .inr ⟨h.1,h.2.2⟩)⟩

private theorem NativeOfferRound.query_count {l : Layer} {I : Inputs} {h : Hash} {H : Heap}
    (round : NativeOfferRound l I h H) :
    storedQueryCount l H + round.reads.length = storedQueryCount l round.offer.heap + 1 := by
  obtain ⟨extra,charge,possible⟩ := round.stop.native_tree_charge round.seek round.shape
  have zero : extra = 0 := possible.elim id (fun r => (r.2 round.hit.act).elim)
  rw [zero,Nat.add_zero] at charge
  unfold NativeOfferRound.reads NativeOfferRound.offer
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
  omega

theorem SeekStop.realized_end {l : Layer} {I : Inputs} {h : Hash} {H : Heap} {L : Ledger}
    {s : MachineState} {n : ℕ} (at0 : AtSeek l I H s) (shape : Shape l H none)
    (stop : SeekStop l I h (fun _ _ => True) ⟨H,.seek,L⟩ n) :
    ∃ t, Realizes l I ((succ l I h)^[n] ⟨H,.seek,L⟩).H t := by
  let c : Config := ⟨H,.seek,L⟩
  let P := detPhases (I := I) (h := h) (Offer := RootHit l I) (books_true l) (fun _ _ r => r)
  have init : P.Real c s := ⟨⟨at0,trivial,shape⟩,fun no => by cases no⟩
  obtain ⟨t,live⟩ := (P.reach (fun _ => True) (fun _ _ _ _ _ => trivial) init trivial stop.early n le_rfl).2
  have endPhase : PhaseReal l I (RootHit l I) ((succ l I h)^[n] ⟨H,.seek,L⟩) t := live.1.1
  simp only [PhaseReal,stop.done] at endPhase
  rcases endPhase with ⟨real,_⟩ | hit
  · exact ⟨t,real⟩
  · exact ⟨t,hit.real⟩

/-- A physical offer tape charges weighted record growth and one query per offer. -/
theorem NativeOfferTape.realized_query_count {l : Layer} {I : Inputs} {h : Hash} {H : Heap}
    {qs : List Query} {offers : List (NativeOffer l I)} (tape : NativeOfferTape l I h H qs offers) :
    ∃ G t extra, Realizes l I G t ∧
      storedQueryCount l H + qs.length = storedQueryCount l G + offers.length + extra ∧ extra ≤ 1 := by
  induction tape with
  | miss seek shape stop _ =>
    obtain ⟨t,real⟩ := stop.realized_end seek shape
    obtain ⟨extra,eq,possible⟩ := stop.native_tree_charge seek shape
    exact ⟨_,t,extra,real,by simpa using eq,by rcases possible with zero | ⟨one,_⟩ <;> omega⟩
  | final round => exact ⟨round.offer.heap,round.state,0,round.hit.real,by simpa using round.query_count,by decide⟩
  | more round _ rest ih =>
    obtain ⟨G,t,extra,real,tail,small⟩ := ih
    have first := round.query_count
    refine ⟨G,t,extra,real,?_,small⟩
    rw [List.length_append,List.length_cons]
    omega

theorem NativeOfferTape.query_count {l : Layer} {I : Inputs} {h : Hash} {H : Heap}
    {qs : List Query} {offers : List (NativeOffer l I)} (tape : NativeOfferTape l I h H qs offers) :
    ∃ G extra, storedQueryCount l H + qs.length = storedQueryCount l G + offers.length + extra ∧ extra ≤ 1 := by
  obtain ⟨G,_,extra,_,count,small⟩ := tape.realized_query_count
  exact ⟨G,extra,count,small⟩

/-- On an accepted tape the final charge is at the heap of the last offer. -/
theorem NativeOfferTape.accepted_end_charge {l : Layer} {I : Inputs} {h : Hash} {H : Heap}
    {qs : List Query} {offers : List (NativeOffer l I)} {last : NativeOffer l I}
    (tape : NativeOfferTape l I h H qs offers) (ending : offers.getLast? = some last)
    (yes : screenedRootOffer l h (last.state.getMem 0x18f0).toNat last.state = true) :
    storedQueryCount l H + qs.length = storedQueryCount l last.heap + offers.length := by
  induction tape with
  | miss => cases ending
  | final round =>
    have same : round.offer = last := Option.some.inj ending
    rw [← same]
    exact round.query_count
  | @more H round rs tail no rest ih =>
    cases tail with
    | nil =>
      have same : round.offer = last := Option.some.inj ending
      rw [← same] at yes
      exact False.elim (Bool.noConfusion (no.symm.trans yes))
    | cons o os =>
      rw [List.getLast?_cons_cons] at ending
      have later := ih ending
      have first := round.query_count
      rw [List.length_append,List.length_cons]
      omega

theorem NativeOfferTape.accepted_query_count {l : Layer} {I : Inputs} {h : Hash} {H : Heap}
    {qs : List Query} {offers : List (NativeOffer l I)} {carry : ℕ} {tag : Option Heap}
    (tape : NativeOfferTape l I h H qs offers) (statuses : NativeOfferStatuses l I h carry tag offers)
    (success : tag.isSome = true) (fixed : ∀ o ∈ offers, (o.state.getMem 0x18f0).toNat = carry) :
    ∃ last ∈ offers, offers.getLast? = some last ∧
      storedQueryCount l H + qs.length = storedQueryCount l last.heap + offers.length := by
  obtain ⟨declined,last,reads,_,yes⟩ := statuses.accepted_prefix success
  have found : last ∈ offers := by simp [reads]
  have ending : offers.getLast? = some last := by simp [reads]
  have native : screenedRootOffer l h (last.state.getMem 0x18f0).toNat last.state = true := by
    rw [fixed last found]
    exact yes
  exact ⟨last,found,ending,tape.accepted_end_charge ending native⟩

#print axioms native_tree_step_charge
#print axioms native_tree_trail_charge
#print axioms SeekStop.realized_end
#print axioms NativeOfferTape.realized_query_count
#print axioms NativeOfferTape.query_count
#print axioms NativeOfferTape.accepted_end_charge
#print axioms NativeOfferTape.accepted_query_count

end
end Alias29.U2752.LogHeap.Logical.Traverse
