import SignLogPaid2752

/-! The actual decision of the physical paid loop at a live scan.
The first lemma compares the restored tape with the real hash only
on the visible prefix. Replacing the overlay in a visit needs LocalStep. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (nonce baseOf)
open Uniform2754.Calls.Digest (Stage)
open Alias29.U2752.Signer.Scan (Invariant Paying)
open PaidSign (Piece)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
attribute [local irreducible] stream SaltWire.seed SaltWire.index message hide

variable {z s : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
    {n k : Nat} {st : St} {a : BitVec 256} {p : Place}
    {Out : Type} {m : Message}
    {visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}

local notation "updated" => Function.update (Prod.snd st) (Refresh.pos (2^25) n) a

/-- The tape holds all previous answers by Live. One update restores
the current answer without a premise on any unread entry. -/
theorem Live'.seen (live : Live' z h mark inv (n+1) (k+1) st s)
    (read : a = h (SaltWire.index z h (2^25 - (n+1)))) :
    Seen z h (overlay z (hide z h) n updated) (2^25 - n) := by
  have len : 2^25 ≤ 2^64 := by decide
  have hs := (hidden z h).outside _ (Refresh.seed_out z)
  have ix (j : Nat) : SaltWire.index z (hide z h) j = SaltWire.index z h j := by
    unfold SaltWire.index
    rw [hs]
  constructor
  · intro q outside
    have no : ¬ ∃ i : Fin (2^25), i.val < 2^25 - n ∧
        q = SaltWire.index z (hide z h) i.val := by
      rintro ⟨i,_,rfl⟩
      apply outside
      unfold SaltWire.index
      exact ⟨_,(stream_index len z _ i).symm⟩
    rw [overlay,dif_neg no]
    exact (hidden z h).outside _ outside
  · intro j hj
    let pos : Fin (2^25) := ⟨j,by omega⟩
    have yes : ∃ i : Fin (2^25), i.val < 2^25 - n ∧
        SaltWire.index z h j = SaltWire.index z (hide z h) i.val := ⟨pos,hj,(ix j).symm⟩
    have same : pos = yes.choose := by
      apply stream_injective len z (h (SaltWire.seed z))
      simpa only [SaltWire.index] using yes.choose_spec.2.trans (ix _)
    rw [overlay,dif_pos yes,← same]
    by_cases cur : pos = Refresh.pos (2^25) n
    · have eq : j = 2^25 - (n+1) := congrArg Fin.val cur
      rw [cur,Function.update_self,eq,read]
    · have ne : j ≠ 2^25 - (n+1) := fun e => cur (Fin.ext e)
      rw [Function.update_of_ne cur]
      exact live.1.tape pos (by change j < _; omega)

/-- Locality identifies the decision with the physical job under h.
No later tape values are required, including at the last paid slot. -/
theorem Live'.visit_eq (live : Live' z h mark inv (n+1) (k+1) st s)
    (read : a = h (SaltWire.index z h (2^25 - (n+1))))
    (loc : LocalStep z (2^25) 26 (RetryPrefix.driver (Phys.jobPhys mark visit) m z (2^25)) h)
    (T : Tariff) :
    (Phys.bridgePhys T mark visit m z (hide z h)).visit n k st a =
      lift updated (Loop.step (Phys.jobPhys mark visit) m (baseOf z h) (2^25) h n st.1) := by
  have hn := live.1.fuel.2
  have hk := live.1.length
  exact congrArg (lift updated) (loc n (by omega) k (by omega) st.1 _ (live.seen read))

/-- On a physical hit the model either prepends the failed stage
or issues. The fee is the tariff entry for this same place and answer. -/
theorem Live'.selected_visit (live : Live' z h mark inv (n+1) (k+1) st s)
    (read : a = h (SaltWire.index z h (2^25 - (n+1)))) (loaded : Loop.Loaded z m)
    (loc : LocalStep z (2^25) 26 (RetryPrefix.driver (Phys.jobPhys mark visit) m z (2^25)) h)
    (pick : Phys.selectPhys mark st.1 a = some p) (T : Tariff) :
    let model := Phys.bridgePhys T mark visit m z (hide z h)
    model.charge n k st a = T.fee p a ∧
    model.visit n k st a =
      match evalWithAnswerFn h (visit (nonce (baseOf z h) (2^25) n) a p) with
      | .inl f => .retry ((p,f)::st.1,updated)
      | .inr _ => .issue := by
  constructor
  · change Phys.chargePhys T mark st.1 a = _
    rw [Phys.chargePhys,pick]
  · have hn := live.1.fuel.2
    have sel : (Phys.jobPhys mark visit).select st.1 a = some p := pick
    rw [live.visit_eq read loc,Loop.step,Loop.nonce_index loaded (by decide) h n (by omega),
      ← read,sel]
    change lift updated (match evalWithAnswerFn h (visit (nonce (baseOf z h) (2^25) n) a p) with
      | .inl f => .retry ((p,f)::st.1)
      | .inr _ => .issue) = _
    cases evalWithAnswerFn h (visit (nonce (baseOf z h) (2^25) n) a p) <;> rfl

/-- It suffices to prove the machine continuations for the actual
outcome at this visit. An issued output must close the path. The
caller supplies the fee bound and the remaining execution in either
case, with the current salt block already spent. -/
theorem paid_of_visits (T : Tariff) (loaded : Loop.Loaded z m)
    (loc : LocalStep z (2^25) 26 (RetryPrefix.driver (Phys.jobPhys mark visit) m z (2^25)) h)
    (paths : ∀ n k st s, Live' z h mark inv (n+1) (k+1) st s →
      let i := 2^25 - (n+1)
      let b := h (SaltWire.index z h i)
      let tape := Function.update st.2 (Refresh.pos (2^25) n) b
      ∀ p, Phys.selectPhys mark st.1 b = some p → 1 ≤ T.fee p b ∧
      ∀ t, Paying s t i b p →
        let result := evalWithAnswerFn h (visit (nonce (baseOf z h) (2^25) n) b p)
        (∀ f, result = .inl f →
          Piece image h (Live' z h mark inv n k ((p,f)::st.1,tape)) t (T.fee p b - 1)) ∧
        (∀ out, result = .inr out → Piece image h (fun _ => False) t (T.fee p b - 1))) :
    PaidOnly' z h mark inv (Phys.bridgePhys T mark visit m z (hide z h)) := by
  intro n k st s live i b p pick
  obtain ⟨fee,step⟩ := live.selected_visit (a := b) rfl loaded loc pick T
  obtain ⟨bound,run⟩ := paths n k st s live p pick
  rw [fee,step]
  refine ⟨bound,?_⟩
  intro t pay
  obtain ⟨retry,issue⟩ := run t pay
  cases answer : evalWithAnswerFn h (visit (nonce (baseOf z h) (2^25) n) b p) with
  | inl f => exact retry f answer
  | inr out => exact issue out answer

#print axioms paid_of_visits
#print axioms Live'.seen
#print axioms Live'.visit_eq
#print axioms Live'.selected_visit
end
end Alias29.U2752.SignerLog.Scan
