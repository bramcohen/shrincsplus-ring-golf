import ReaderFieldsIsolated2752
import SignLogOwnerCopied2752

/-! Project isolated equality to all low saved triples. See R9aFields2752. -/
namespace Alias29.U2752.SignerLog.CapIssue.Writer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open Signer.Scan
open PathWire.Selected (Offer)
open PathWire (observed)
open Attached.Route (FixedHead)
open OwnerFinish (input expected)
open Alias29.Contest.SaltWire (Salt)
open Signer.PackValue (triple)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {h g : Hash} {cut : MachineState → Prop} {z s t x y u v : MachineState}
  {n m : ℕ} {qs rs : List Query} {k : Fin 4} {i j : ℕ} {sa sb : Salt}

theorem plain_input {a : BitVec 256} {ps : Lower.Pairs} {d : ℕ}
    (hd : d = 1 ∨ 4 ≤ d ∧ d < 48) :
    input i ps x a d = (triple x.mem d).toNat := by
  unfold input
  rw [expected,dif_neg (by omega),OwnerCodec.replacement,if_neg (by omega),
    if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rfl

theorem low_projection
    (p : Prefix image h cut z s n) (a : TracePrefix h cut z s n qs)
    (q : Prefix image g cut z t m) (b : TracePrefix g cut z t m rs)
    (common : ∀ r ∈ qs, r ∈ rs → h r = g r)
    (l : Offer x s k i h sa) (r : Offer y t k j g sb)
    (left : FixedHead u x) (right : FixedHead v y)
    (d : ℕ) (hd : d = 1 ∨ 4 ≤ d ∧ d < 48) :
    triple u.mem d = triple v.mem d := by
  rw [← left d (by omega) (by omega) (by omega),← right d (by omega) (by omega) (by omega)]
  apply BitVec.eq_of_toNat_eq
  obtain ⟨guard,marks,_⟩ := isolated_head p a q b common l r
  let F := input i (observed k i x) x (h (Stores.OwnerOffer.query x))
  let G := input j (observed k j y) y (g (Stores.OwnerOffer.query y))
  have eq : F d = G d := by
    rcases hd with rfl | bound
    · exact congrArg Fin.val guard
    · let e : Fin 131 := ⟨d-2,by omega⟩
      have mark : F (2+e.val) = G (2+e.val) := congrArg Fin.val (congrFun marks e)
      rwa [show 2+e.val = d by dsimp [e]; omega] at mark
  unfold F G at eq
  rwa [plain_input hd,plain_input hd] at eq

#print axioms plain_input
#print axioms low_projection
end Alias29.U2752.SignerLog.CapIssue.Writer
