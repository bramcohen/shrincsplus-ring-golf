import Uniform2752NonceTopSource
import SignPathStrip

/-! See ReaderTopFields2752. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open SignerLog.Scan.TargetStages.Retry.A5 (Paid Launch)
open Signer.Scan
open Signer.Scan.PathWire (topCount profile topNode words top_count)
open Signer.SaveTop (slot source)
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 20000

theorem topFields {x y : Paid} {d e w v : MachineState}
    (lx : Launch x d w) (ly : Launch y e v) (place : x.p = y.p)
    (eq : evalWithAnswerFn x.h (fullPass (inputLeaves x.h x.sk)) =
      evalWithAnswerFn y.h (fullPass (inputLeaves y.h y.sk))) :
    (HT3.nonceValue d x.p.2.2.2.val = HT3.nonceValue e y.p.2.2.2.val ∧
      HT3.label d x.p.2.2.2.val = HT3.label e y.p.2.2.2.val) ∧
    ∀ j, j < topCount (profile x.p) → topNode x.p d j = topNode y.p e j := by
  obtain ⟨a,got,_⟩ := answer_root x.top
  obtain ⟨s,left,sl⟩ := selectedData lx got
  obtain ⟨t,right,sr⟩ := selectedData ly (eq.symm.trans got)
  have cells (i : ℕ) (lo : 2 ≤ i) (hi : i < 824) :
      words d (slot i) = words e (slot i) ∧
      (412 ≤ i → half d (slot i + 16) 0 = half e (slot i + 16) 0) := by
    have l := sl.saved i lo hi
    have r := sr.saved i lo hi
    obtain ⟨b,u,z⟩ := commonSource left right i lo hi
    cases b with
    | low val k n =>
      rw [atTree] at u z
      obtain ⟨_,_,_,p,q,m⟩ := u
      obtain ⟨_,_,_,p',q',m'⟩ := z
      refine ⟨by rw [words,words,l.low,l.high,r.low,r.high,p,q,p',q'],?_⟩
      intro leaf
      unfold half
      rw [l.leaf leaf,r.leaf leaf]
      exact m.trans m'.symm
    | up val k b c =>
      rw [atTree] at u z
      obtain ⟨_,_,bound,p,q,_⟩ := u
      obtain ⟨_,_,_,p',q',_⟩ := z
      exact ⟨by rw [words,words,l.low,l.high,r.low,r.high,p,q,p',q'],fun h => absurd h (Nat.not_le.mpr bound)⟩
  rw [← place]
  have row := x.p.2.2.2.isLt
  refine ⟨⟨?_,?_⟩,?_⟩
  · obtain ⟨lo,hi⟩ := HT3.leaf_bounds row
    have h := (cells (HT3.leaf x.p.2.2.2.val) (by omega) hi).2 lo
    apply BitVec.eq_of_toNat_eq
    unfold HT3.nonceValue
    rw [BitVec.zeroExtend,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
      BitVec.toNat_setWidth_of_le (by decide)]
    exact h
  · obtain ⟨lo,hi⟩ := HT3.sibling_bounds row (Nat.zero_le _)
    exact congrArg (fun p : Word × Word => HT3.value p.1 p.2) (cells _ lo hi).1
  · intro j hj
    have bound : topCount (profile x.p) - (j+1) + 1 ≤ HT3.top x.p.2.2.2.val := by
      have := top_count x.p
      omega
    obtain ⟨lo,hi⟩ := HT3.sibling_bounds row bound
    exact (cells _ lo hi).1

#print axioms topFields
end Alias29.U2752.Top.Mem.SignerHeap
