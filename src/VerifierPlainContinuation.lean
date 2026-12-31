import VerifierPlainReject
import VerifierPlainResult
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
#print axioms bind
#print axioms with_remaining
end Alias29.U2752.Verifier.FirstPlain
