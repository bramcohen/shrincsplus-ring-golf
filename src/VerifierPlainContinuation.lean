import VerifierPlainReject
import VerifierPlainResult

/-! Compose the layer at a fixed HASH. Only a successful layer spends
the continuation allowance. Charge actual plain calls so that the
nine remaining digits can use the balance of the decoded sum. -/
namespace Alias29.U2752.Verifier.FirstPlain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.CountScreen hiding row
open Uniform2752.Digest (Accepted)
open Keygen.RootPackets (Pair)
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1000000

variable {s : MachineState} {a : Accepted} {p : Pair} {h : Hash}
  {k l : Fin 4} {w : Wire.Sig2752 k} {post : MachineState → Prop} {B O : ℕ}

/-- Supply any continuation that fits after the charges of this
specific decoded word. Early HALTs have no continuation premise. -/
theorem bind (e : DrawEntry.Entry s a l p) (r : Unpack.Records s w)
    (first : 1 ≤ B) (early : failBudget l ≤ O)
    (tail : ∀ u v, Done s u h a w l p v →
      ∃ b o, FixedSegment image h post u b o ∧ 1 + calls l v + b ≤ B ∧
        ordinary l (bits h a l p) v + o ≤ O) :
    FixedSegment image h post s B O := by
  rcases FirstPlain.cases w l (bits h a l p) with ⟨v,pass⟩ | ⟨pc,i,c,bad⟩
  · obtain ⟨u,d,run⟩ := advance e r pass
    obtain ⟨b,o,seg,hb,ho⟩ := tail u v d
    exact (run.segment.bind (b' := b) (o' := o) (by rintro _ rfl; exact seg)).weaken hb ho
  · obtain ⟨u,stop⟩ := reject e r bad
    exact (stop.segment post).weaken first early

/-- Keep one block and 21 ordinary cycles per trailing call available
at PC 9212. All other work after the plain group goes into B and O. -/
theorem with_remaining (e : DrawEntry.Entry s a l p) (r : Unpack.Records s w)
    (tail : ∀ u v, Done s u h a w l p v →
      FixedSegment image h post u (remaining l v + B) (21 * remaining l v + O)) :
    FixedSegment image h post s (1 + newV l.val + B) (budget l (newV l.val) + O) := by
  refine bind e r (by omega) (Nat.le_trans (limits l).1 (Nat.le_add_right _ O)) ?_
  intro u v d
  have total := d.pass.total
  have timing := d.cost.2
  refine ⟨_,_,tail u v d,by omega,?_⟩
  unfold budget at timing ⊢
  omega

/-- Standalone bound when the next stage starts at pair writing. -/
theorem segment (e : DrawEntry.Entry s a l p) (r : Unpack.Records s w) (h : Hash) :
    FixedSegment image h (fun u => ∃ v, Done s u h a w l p v) s
      (1 + newV l.val) (budget l (newV l.val)) := by
  refine with_remaining (B := 0) (O := 0) e r ?_
  intro u v d
  exact (FixedSegment.next ⟨v,d⟩).weaken (Nat.zero_le _) (Nat.zero_le _)

end Alias29.U2752.Verifier.FirstPlain
