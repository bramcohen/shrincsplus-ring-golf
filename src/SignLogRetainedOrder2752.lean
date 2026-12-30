import SignLogRetainedPair2752
import SignLogRetainedEdges2752

/-! See SignLogRetainedOrder2752.md. -/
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
open Verifier.PathBudget (width start repeats handoff)
open PathWire (slot topCount ownerStart owner ownerNode lowerNode topNode)
variable {j : Fin 36} {m : ℕ}
open Verifier.PathBudget (leafIndex cutoff)
open Keygen.RootPackets (Pair)
variable {r : Retained x d w z s i}

def packCell (s : MachineState) (p : Word) : BitVec 128 :=
  s.getMem (p+8) ++ s.getMem p

theorem pack_read (s : MachineState) (p : Word) :
    BitVec.ofNat 128 (readSibling s p) = packCell s p := by
  have e : readSibling s p = (packCell s p).toNat := by
    rw [readSibling,HT3.value,packCell,BitVec.toNat_append,
      ← Nat.shiftLeft_add_eq_or_of_lt (s.getMem p).isLt,Nat.shiftLeft_eq,Nat.add_comm]
  rw [e,BitVec.ofNat_toNat]

theorem mask_zero (v : Word) (j : ℕ) (hj : j < 64) :
    v &&& HT3.word (2^j) = 0 ↔ (v >>> j).toNat % 2 = 0 := by
  have eq := Nat.mod_add_div (v.toNat &&& 2^j) (2^j)
  rw [Nat.and_mod_two_pow,Nat.mod_self,Nat.and_zero,Nat.zero_add,Nat.and_div_two_pow,
    Nat.div_self (by positivity),Nat.and_one_is_mod] at eq
  rw [← BitVec.toNat_inj,HT3.word,BitVec.toNat_and,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hj),← eq,
    show (0 : Word).toNat = 0 from rfl,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  exact mul_eq_zero.trans (or_iff_right (by positivity))

theorem pack_order (s : MachineState) (p : Word × Word) (v : Word) (j : ℕ)
    (hj : j < 64) (hp : p = (s.getReg .x17,s.getReg .x18)) :
    Verifier.Last.ordered (v >>> j)
      (packCell s (if v &&& HT3.word (2^j) = 0 then p.1 else p.2))
      (BitVec.ofNat 128 (readSibling s (if v &&& HT3.word (2^j) = 0 then p.2 else p.1))) =
        callbackPair s := by
  rw [pack_read,hp,Verifier.Last.ordered]
  by_cases e : v &&& HT3.word (2^j) = 0
  · simp only [if_pos e,if_pos ((mask_zero v j hj).mp e)]
    rfl
  · simp only [if_neg e,if_neg (mt (mask_zero v j hj).mpr e)]
    rfl

def Retained.lowerCell (r : Retained x d w z s i) (l : Lower.Layer) (m : ℕ) :=
  packCell (r.pr.first l) (Lower.chosen l (PathWire.row x.p l) (m+1) (r.pr.pairs l))

def Retained.nodes (r : Retained x d w z s i) (g : Fin 5) (m : ℕ) :=
  match g.val with
  | 0 => packCell s (OwnerPath.chosen x.rowIndex m (observed (profile x.p) x.rowIndex s))
  | 1 => r.lowerCell .ht0 m
  | 2 => r.lowerCell .ht1 m
  | 3 => r.lowerCell .ht2 m
  | _ => packCell d (HT3.ptr (HT3.node x.p.2.2.2.val (m+1)))

def Retained.dirAt (r : Retained x d w z s i) (l : Fin 4) :=
  leafIndex l (leafWord r.a l) >>> (1:ℕ)

theorem Retained.ownerDir (r : Retained x d w z s i) :
    Verifier.LoadedPath.direction r.a = HT3.word x.rowIndex := by
  let q : Alias29.Digest.Accepted :=
    ⟨r.a.val.toFin,r.a.property.1,r.a.property.2.1,r.a.property.2.2.1,
      r.a.property.2.2.2.trans_le (by decide)⟩
  have route : (Verifier.RingDigits.routeOf r.a).1.val =
      (Alias29.Digest.limbs q.val).1.val / 2^29 % 64 :=
    Alias29.Images.Fields.routeOne q
  have low : (Alias29.Digest.limbs q.val).1.val % 2^64 =
      (r.a.val.extractLsb' 0 64).toNat := by
    exact (Alias29.Digest.rawBits_low q.val).trans (Alias29.Images.Hot.xraw_nat r.a.val).symm
  have h : Verifier.OwnerRoot.depth r.a = OwnerPath.height (PathWire.owner (profile x.p)) := by
    rw [Verifier.OwnerRoot.depth_eq,← r.idx]
    exact (show ∀ k : Fin 4, 4 + k.val % 2 + k.val / 2 = OwnerPath.height (PathWire.owner k)
      by decide +kernel) (profileIndex r.a)
  change HT3.word ((Verifier.RingDigits.routeOf r.a).1.val % 2^Verifier.OwnerRoot.depth r.a) =
    HT3.word (PathWire.ownerRow x.a (profile x.p))
  rw [route,h,PathWire.ownerRow,r.digest,← low]
  have div : 2^OwnerPath.height (PathWire.owner (profile x.p)) ∣ 64 :=
    (show ∀ k : Fin 4, 2^OwnerPath.height (PathWire.owner k) ∣ 64 by decide +kernel) _
  have same : ∀ n : ℕ, n / 2^29 % 64 = n % 2^64 / 2^29 % 64 := by
    intro n
    have dv : 2^29 * 64 ∣ (2^64 : Nat) := ⟨2^29,rfl⟩
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd n dv]
  rw [same,
    Nat.mod_mod_of_dvd _ div]

theorem Retained.ownerPair (r : Retained x d w z s i) :
    rawPair r 0 (r.nodes 0) (Verifier.LoadedPath.direction r.a)
      (repeats (profileIndex r.a) 0) = r.pair 0 := by
  have h : ∀ k : Fin 4, repeats k 0 = OwnerPath.top (PathWire.owner k) ∧
      OwnerPath.top (PathWire.owner k) < 64 := by decide +kernel
  rw [rawPair,r.ownerDir,r.idx,(h _).1]
  exact pack_order s _ (HT3.word x.rowIndex) _ (h (profile x.p)).2
    (PathWire.observed_top (profile x.p) x.rowIndex s)

theorem Retained.directionZero (r : Retained x d w z s i) :
    leafIndex 0 (leafWord r.a 0) = HT3.word (Lower.route .ht0 (PathWire.row x.p .ht0)) := by
  change leafIndex 0 (HT3.word (layout r.a).1.1.1.val) = HT3.word x.p.1.val
  rw [r.place,leafIndex,show cutoff 0 = 512 by decide +kernel,if_pos]
  rw [HT3.word,BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.p.1.isLt

theorem Retained.directionTwo (r : Retained x d w z s i) :
    leafIndex 2 (leafWord r.a 2) = HT3.word (Lower.route .ht2 (PathWire.row x.p .ht2)) := by
  change leafIndex 2 (HT3.word (layout r.a).1.1.2.2.1.val) = HT3.word x.p.2.2.1.val
  rw [r.place,leafIndex,show cutoff 2 = 512 by decide +kernel,if_pos]
  rw [HT3.word,BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.p.2.2.1.isLt

theorem Retained.directionOne (r : Retained x d w z s i) :
    leafIndex 1 (leafWord r.a 1) = HT3.word (Lower.route .ht1 (PathWire.row x.p .ht1)) := by
  change leafIndex 1 (HT3.word (layout r.a).1.1.2.1.val) =
    HT3.word (if x.p.2.1.val < 960 then x.p.2.1.val else x.p.2.1.val - 480)
  have h : x.p.2.1.val < 992 := x.p.2.1.isLt
  have hv : (HT3.word x.p.2.1.val).toNat = x.p.2.1.val := by
    rw [HT3.word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (by decide))]
  rw [r.place,leafIndex,show cutoff 1 = 960 by decide +kernel,hv]
  split
  · rfl
  · rename_i deep
    have le : 480 ≤ x.p.2.1.val := Nat.le_trans (by decide : 480 ≤ 960) (Nat.le_of_not_gt deep)
    have add : HT3.word x.p.2.1.val = HT3.word (x.p.2.1.val - 480) + HT3.word 480 := by
      unfold HT3.word
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel le]
    rw [add]
    exact BitVec.add_sub_cancel _ _

theorem Retained.lowerOrder (r : Retained x d w z s i) (l : Lower.Layer) (j : Fin 4)
    (dir : leafIndex j (leafWord r.a j) = HT3.word (Lower.route l (PathWire.row x.p l)))
    (picks : ∀ k : Fin 4, repeats k j.succ + 1 = PathWire.count k l ∧ PathWire.count k l < 64)
    (left : (r.pr.first l).getReg .x17 =
      (r.pr.pairs l (Lower.depth l (PathWire.row x.p l))).1)
    (right : (r.pr.first l).getReg .x18 =
      (r.pr.pairs l (Lower.depth l (PathWire.row x.p l))).2) :
    Verifier.Last.ordered (r.dirAt j >>> repeats (profileIndex r.a) j.succ)
        (r.lowerCell l (repeats (profileIndex r.a) j.succ))
        (BitVec.ofNat 128 (r.lowerValue l (repeats (profileIndex r.a) j.succ))) =
      callbackPair (r.pr.first l) := by
  have step (v : Word) (n : ℕ) : (v >>> (1:ℕ)) >>> n = v >>> (n+1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
      pow_succ,Nat.mul_comm (2^1)]
  have idx := picks (profile x.p)
  rw [Retained.dirAt,dir,step,r.idx,Retained.lowerCell,Retained.lowerValue,idx.1]
  rw [PathWire.lower_count] at left right
  exact pack_order (r.pr.first l) (r.pr.pairs l (PathWire.count (profile x.p) l))
    (HT3.word (Lower.route l (PathWire.row x.p l))) _ idx.2 (Prod.ext left.symm right.symm)

theorem KeptHead.nextPair (h : KeptHead r) (j : Fin 3) :
    rawPair r j.succ.castSucc (r.nodes j.succ.castSucc) (r.dirAt j.castSucc)
      (repeats (profileIndex r.a) j.succ.castSucc) = r.pair j.succ := by
  have cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases cases3 j with rfl | rfl | rfl
  · exact r.lowerOrder .ht0 0 r.directionZero (by decide +kernel)
      h.stages.pickZero.left h.stages.pickZero.right
  · exact r.lowerOrder .ht1 1 r.directionOne (by decide +kernel)
      h.stages.pickOne.left h.stages.pickOne.right
  · exact r.lowerOrder .ht2 2 r.directionTwo (by decide +kernel)
      h.stages.pickTwo.left h.stages.pickTwo.right

#print axioms packCell
#print axioms Retained.lowerCell
#print axioms Retained.nodes
#print axioms Retained.dirAt

#print axioms pack_read
#print axioms mask_zero
#print axioms pack_order
#print axioms Retained.ownerDir
#print axioms Retained.ownerPair
#print axioms Retained.directionZero
#print axioms Retained.directionTwo
#print axioms Retained.directionOne
#print axioms Retained.lowerOrder
#print axioms KeptHead.nextPair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
