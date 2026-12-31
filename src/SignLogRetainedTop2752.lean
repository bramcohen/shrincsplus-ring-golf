import SignLogRetainedWords2752
import SignLogCapIssueKey2752
import Top2752Narrow

/-! See SignLogRetainedTop2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open PathWire (profile observed)
open PathWire.Selected (Offer Opp Tail)
open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (Done)
open Uniform2752.Digest (Accepted pick layout good)
open Uniform2752.GiveUp.Phys.LogCapPrefix
open Verifier.Descriptors (profileIndex)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
attribute [local irreducible] msg Alias29.Contest.SaltWire.index
open Attached.Route (HeadFrame HeadTrail OwnerInputs)
open PathWire (Span)
open Alias29.Images.FieldTree (Node InMerkle)
open Verifier.Reference.Selected (leafWord)
variable {x : Paid} {d w u z a b s t i : MachineState} {y : ℕ}
open Verifier.PathBudget (leafIndex cutoff repeats)

theorem Paid.rootLow (x : Paid) :
    x.roots.1.toNat % 2^19 = x.roots.2.toNat % 2^19 := by
  have e := x.top
  unfold Top.root at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_map] at e
  cases ho : evalWithAnswerFn x.h
      (Top.scanFull.run (Top.triples (evalWithAnswerFn x.h (Top.leaves x.sk)))) with
  | none => rw [ho] at e; cases e
  | some ab =>
    obtain ⟨l,r⟩ := ab
    rw [ho] at e
    have eq : some (Top.scanFull.pair (l,r)) = some x.roots := e
    rw [← Option.some.inj eq]
    have matchLow := Top.fullPass_agree x.h
      (Top.triples (evalWithAnswerFn x.h (Top.leaves x.sk))) (a := l) (b := r) ho
    have dv : (2:ℕ)^19 ∣ 2^120 := pow_dvd_pow 2 (by decide)
    rw [Nat.mod_mod_of_dvd _ dv,Nat.mod_mod_of_dvd _ dv] at matchLow
    exact matchLow

theorem Paid.rootSides (x : Paid) :
    InMerkle x.along ∧ InMerkle x.across ∧
      x.along.toNat % 2^19 = x.across.toNat % 2^19 := by
  obtain ⟨l,r⟩ := Top.root_small x.h x.sk x.top
  unfold Paid.along Paid.across
  split
  · exact ⟨l,r,x.rootLow⟩
  · exact ⟨r,l,x.rootLow.symm⟩

theorem rootWidth {v : Node} (b : InMerkle v) : (v.setWidth 128).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (lt_of_lt_of_le b (by decide))]

theorem topRepeat (p : Uniform2752.Digest.Place) :
    repeats (profile p) (3 : Fin 4).succ = if p.2.2.2.val < 312 then 7 else 6 := by
  have tab : ∀ k : Fin 4, repeats k (3 : Fin 4).succ = if k.val < 2 then 7 else 6 :=
    by decide +kernel
  rw [tab]
  change (if Stores.profileNumber p < 2 then 7 else 6) = _
  unfold Stores.profileNumber
  split_ifs <;> omega

theorem topParity (p : Uniform2752.Digest.Place) :
    (Verifier.PathFull.direction (profile p) 3 (BitVec.ofNat 64 p.2.2.2.val)).toNat % 2 = 0 ↔
      p.2.2.2.val < 256 := by
  have lt : p.2.2.2.val < 412 := p.2.2.2.isLt
  have sm : (BitVec.ofNat 64 p.2.2.2.val).toNat = p.2.2.2.val := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [Verifier.PathFull.direction,topRepeat,leafIndex,sm,show cutoff 3 = 312 by decide +kernel]
  split
  · rw [BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,sm,
        Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    omega
  · rw [BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,BitVec.toNat_sub,sm,
        show (BitVec.ofNat 64 312 >>> (1:ℕ)).toNat = 156 by rfl,
        Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    omega

theorem Retained.order (r : Retained x d w z s i) :
    Verifier.Last.ordered (Verifier.PathFull.direction (profileIndex r.a) 3 (leafWord r.a 3))
      (x.along.setWidth 128) (x.across.setWidth 128) = KeygenTie.narrow x.roots := by
  have leaf : leafWord r.a 3 = BitVec.ofNat 64 x.p.2.2.2.val := by
    change BitVec.ofNat 64 (layout r.a).1.1.2.2.2.val = _
    rw [r.place]
  rw [Verifier.Last.ordered,r.idx,leaf,topParity]
  unfold Paid.along Paid.across
  split <;> rfl

theorem Retained.token (r : Retained x d w z s i) :
    (layout r.a).2.val = Top.token x.across := by
  rw [r.mark]
  change Top.markFor x.roots (layout r.a).1.1.2.2.2.val = _
  rw [r.place]
  rfl

theorem Retained.terminal (r : Retained x d w z s i)
    (f : Front x d w y u z a b) (l : Launch x d w) (k : Held a b s t)
    (p : RootWordsAt x.roots x.old) {e : BitVec 128} (endAt : e = x.along.setWidth 128) :
    let v := x.across.setWidth 128
    v.toNat < 131 * 2^120 ∧
    r.wire.top.val = v.toNat / 2^19 / (5 * 75723) ∧
    (layout r.a).2.val = v.toNat / 2^19 / 5 % 75723 ∧
    e.toNat % 2^19 = v.toNat % 2^19 ∧
    evalWithAnswerFn x.h (Alias29.Images.Pk.root (Verifier.Last.ordered
      (Verifier.PathFull.direction (profileIndex r.a) 3 (leafWord r.a 3)) e v)) =
      CapIssue.packetKey x.h x.roots := by
  obtain ⟨left,right,lo⟩ := x.rootSides
  dsimp only
  rw [endAt,rootWidth left,rootWidth right,r.order]
  exact ⟨right,r.quotient f l k p,r.token,lo,rfl⟩

#print axioms Paid.rootLow
#print axioms Paid.rootSides
#print axioms rootWidth
#print axioms topRepeat
#print axioms topParity
#print axioms Retained.order
#print axioms Retained.token
#print axioms Retained.terminal
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
