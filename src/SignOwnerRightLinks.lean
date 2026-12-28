import SignOwnerLazyNext
import SignOwnerInsertFrame
import SignMenuTipWord

/-! Statement and proofs; built by the lead before landing.

The right record of the height holds its link word at the offset 16. The third menu visit writes
only its own list and frame, the dispatch writes only the parent step, the joined insertion writes
only the parent record and the draw writes one counter word. So the word of the right record at
the end of an `AfterThird` is the word of the state at the end of the first pair. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores
open Owner (Height Target)
set_option autoImplicit false

variable {A : Word → Prop} {old d s v t u y : MachineState} {p : Place} {n b k : Nat} {q : Hash}

private theorem rightFacts {h : Height} {x : Word} {k f z len o : Nat}
    (tg : Target h x k f z len o) :
    0x103000 ≤ (h.rightRecord + 16).toNat ∧ (h.rightRecord + 16).toNat ≠ f ∧
    ((h.rightRecord + 16).toNat < z ∨ z + 32 * len + 32 ≤ (h.rightRecord + 16).toNat) := by
  cases tg <;> cases h <;> decide

private theorem rightPlace (h : Height) :
    0x103000 ≤ (h.rightRecord + 16).toNat ∧ h.rightRecord + 16 ≠ h.parentPtr ∧
    ((h.rightRecord + 16).toNat < h.parentRecord.toNat ∨
      h.parentRecord.toNat + 32 ≤ (h.rightRecord + 16).toNat) := by
  cases h <;> decide

theorem Third.right_word (r : Third A old d p n b q s v t) :
    ∃ x, AfterPair A old d p n b q s v x ∧
      t.getMem ((Route.height p).rightRecord + 16) = x.getMem ((Route.height p).rightRecord + 16) := by
  obtain ⟨x,w,m,k,f,z,len,o,prior,visit,_,_,_,out,_⟩ := r.trace
  obtain ⟨f1,f2,f3⟩ := rightFacts visit.target
  refine ⟨x,prior,?_⟩
  have fr := out.frame ((Route.height p).rightRecord + 16) (visit.entry.outside _ (by omega)) f2
    (by rcases f3 with c|c <;> omega)
    (by
      intro i found
      have := OwnerTip.search_found found
      rcases f3 with c|c <;> omega)
  exact fr.trans (congrFun visit.mem _)

theorem AfterThird.right_link (a : AfterThird A old d p n b q s v t u y k) :
    ∃ x, AfterPair A old d p n b q s v x ∧
      y.getMem ((Route.height p).rightRecord + 16) = x.getMem ((Route.height p).rightRecord + 16) := by
  obtain ⟨far,ne,ap⟩ := rightPlace (Route.height p)
  rcases a.before.outcome with ⟨o₁,disp,_⟩|⟨w,disp,_,_,joined⟩
  · obtain ⟨x,prior,hx⟩ := disp.source.right_word
    refine ⟨x,prior,?_⟩
    rw [a.next.outside _ (Or.inr far),disp.decision.outside _ (Or.inr far)]
    exact hx
  · obtain ⟨x,prior,hx⟩ := disp.source.right_word
    refine ⟨x,prior,?_⟩
    rw [a.next.outside _ (Or.inr far),joined.keep_outside _ (by omega) ne ap,
      disp.decision.outside _ (Or.inr far)]
    exact hx

#print axioms Third.right_word
#print axioms AfterThird.right_link
end Alias29.U2752.Signer.Scan.Attached.Route
