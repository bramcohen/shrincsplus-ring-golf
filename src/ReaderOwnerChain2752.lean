import ReaderOwnerCache2752
import SignLogLinkedRows2752

/-! See ReaderOwnerChain2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords)
open Signer.MenuChain (Triple unpack absorb packet pairTag serial zero walk spec load)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def nodeOf (x : Triple) : Alias29.U2752.Verifier.Unary.Node := ⟨x.lo,x.mid,x.hi⟩

theorem blockEq {x y : ℕ → Word} (same : ∀ i, i < 8 → x i = y i) :
    mkQuery 1 le_rfl x = mkQuery 1 le_rfl y := by
  have eq : packWords (8*1) x = packWords (8*1) y := by
    unfold packWords
    apply congrArg (BitVec.ofNat _)
    apply Finset.sum_congr rfl
    intro i hi
    rw [same i (Finset.mem_range.mp hi)]
  unfold mkQuery
  rw [eq]

theorem menuPair (H b : Word) (x y : Triple) :
    Signer.MenuChain.query H b x y =
      mkQuery 1 le_rfl (Alias29.U2752.Verifier.RingPair.words H b (Alias29.U2752.Verifier.RingWalk.limb (nodeOf x)) (Alias29.U2752.Verifier.RingWalk.limb (nodeOf y))) := by
  apply blockEq
  intro i hi
  interval_cases i <;> rfl

theorem menuUnary (H b : Word) (x : Triple) :
    Signer.MenuChain.query H b x zero = Alias29.U2752.Verifier.Unary.query H b (nodeOf x) := by
  apply blockEq
  intro i hi
  interval_cases i <;> first | rfl | simp [packet,Alias29.U2752.Verifier.Unary.words,zero,nodeOf]

theorem menuDecode (v : BitVec 256) : nodeOf (unpack v) = Alias29.U2752.Verifier.Unary.decode v 131 := by
  have eq : rv64_remu (v.extractLsb' 128 64) 131 =
      BitVec.ofNat 64 ((v.extractLsb' 128 64).toNat % 131) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ (by decide), show (131 : Word).toNat = 131 by decide,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (v.extractLsb' 128 64).toNat % 131 < 2^64)]
  simp only [nodeOf,unpack,Alias29.U2752.Verifier.Unary.decode,eq,Signer.MenuChain.w]

variable (q : Hash) (H : Word) (B d n : ℕ) (x : Triple)

theorem menuStep :
    nodeOf (absorb q H (serial B n) x zero) =
      Alias29.U2752.Verifier.Unary.decode (q (Alias29.U2752.Verifier.Unary.query H (Alias29.U2752.Verifier.Unary.tag (BitVec.ofNat 64 B) n) (nodeOf x))) 131 := by
  rw [absorb,menuDecode,menuUnary,serial,Signer.MenuChain.w,BitVec.ofNat_add,Alias29.U2752.Verifier.Unary.tag]

theorem walkEnd :
    Alias29.U2752.Verifier.Unary.ordinary q H (BitVec.ofNat 64 B) n (nodeOf x) = nodeOf (walk q H B d n x).1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Alias29.U2752.Verifier.Unary.ordinary,← menuStep,walk]
    exact ih _

theorem walkSaved (le : d ≤ n) :
    Alias29.U2752.Verifier.Unary.ordinary q H (BitVec.ofNat 64 B) d (nodeOf (walk q H B d n x).2) =
      nodeOf (walk q H B d n x).1 := by
  induction n generalizing x with
  | zero =>
    have : d = 0 := by omega
    subst d
    rfl
  | succ n ih =>
    by_cases e : d = n+1
    · have saved : (walk q H B d (n+1) x).2 = x := by rw [walk]; simp only [if_pos e]
      rw [saved, e]
      exact walkEnd q H B (n+1) (n+1) x
    · simp only [walk,if_neg e]
      exact ih _ (by omega)

theorem specSaved (s : MachineState) (nonce : ℕ) (le : d ≤ 7) :
    Alias29.U2752.Verifier.Unary.ordinary q H (BitVec.ofNat 64 B) d (nodeOf (spec q s H B d nonce).2) =
      nodeOf (spec q s H B d nonce).1 :=
  walkSaved q H B d 7 _ le

theorem specEnd (s : MachineState) (nonce : ℕ) :
    let l := nodeOf (load s (s.getReg .x6))
    let r := nodeOf (load s (s.getReg .x7))
    Alias29.U2752.Verifier.Unary.ordinary q H (BitVec.ofNat 64 B) 7
      (Alias29.U2752.Verifier.Unary.decode (q (mkQuery 1 le_rfl (Alias29.U2752.Verifier.RingPair.words H (pairTag B nonce)
        (Alias29.U2752.Verifier.RingWalk.limb l) (Alias29.U2752.Verifier.RingWalk.limb r)))) 131) = nodeOf (spec q s H B d nonce).1 := by
  dsimp only [spec]
  rw [← walkEnd,absorb,menuDecode,menuPair]

#print axioms blockEq
#print axioms menuPair
#print axioms menuUnary
#print axioms menuDecode
#print axioms menuStep
#print axioms walkEnd
#print axioms walkSaved
#print axioms specSaved
#print axioms specEnd
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
