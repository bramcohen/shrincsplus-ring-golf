import ReaderWriterReceipt2752
import SignLogTraceReplay2752

/-! Compare typed returns even with different prefix lengths. See R9aFields2752. -/
namespace Alias29.U2752.SignerLog.CapIssue.Writer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix replay_glue glue)
open Signer.Scan.PathWire.Selected (Offer Tail witness)
open Signer.Scan.PathWire (observed)
open Alias29.Contest.SaltWire (Salt)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {h g : Hash} {cut : MachineState → Prop} {z s t x y : MachineState}
  {n m : ℕ} {qs rs : List Query} {k : Fin 4}

theorem isolated_eq {v w : Wire.Sig2752 k}
    (p : Prefix image h cut z s n) (a : TracePrefix h cut z s n qs)
    (q : Prefix image g cut z t m) (b : TracePrefix g cut z t m rs)
    (common : ∀ r ∈ qs, r ∈ rs → h r = g r)
    (left : TypedSig s k v) (right : TypedSig t k w) : v = w := by
  obtain ⟨⟨l,_⟩,⟨r,_⟩⟩ := replay_glue p a q b common
  obtain ⟨T,tail,halt,buf⟩ := left.halt (glue h g qs)
  have run := (arrived_of_prefix l).trans tail
  have eq := stored_output run halt (arrived_of_prefix r) right
  exact Wire.pack_injective k (buf.symm.trans eq)

theorem isolated_head {i j : ℕ} {sa sb : Salt}
    (p : Prefix image h cut z s n) (a : TracePrefix h cut z s n qs)
    (q : Prefix image g cut z t m) (b : TracePrefix g cut z t m rs)
    (common : ∀ r ∈ qs, r ∈ rs → h r = g r)
    (l : Offer x s k i h sa) (r : Offer y t k j g sb) :
    l.ok.head.guard = r.ok.head.guard ∧ l.ok.head.marks = r.ok.head.marks ∧
    l.ok.head.ringNonce = r.ok.head.ringNonce := by
  obtain ⟨u,hu,_⟩ := witness l
  obtain ⟨v,hv,_⟩ := witness r
  have eq := isolated_eq (v := l.ok.head.attach u) (w := r.ok.head.attach v)
    p a q b common hu hv
  exact ⟨congrArg Wire.Sig2752.guard eq,congrArg Wire.Sig2752.marks eq,
    congrArg Wire.Sig2752.ringNonce eq⟩

#print axioms isolated_eq
#print axioms isolated_head
end Alias29.U2752.SignerLog.CapIssue.Writer
