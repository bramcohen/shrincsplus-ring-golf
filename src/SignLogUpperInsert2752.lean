import SignLogUpperBucket2752

/-! See SignLogUpperScan2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count choose)
open Alias29.Shortage (Ans)
open Uniform2752.JoinLabel (Fits divisor rem_val)
open OwnerModel (labelDec label_mod)
open Traverse

variable {l : Layer} {H : Heap} {xs : List Label} {v : Ans}

def tipDec (l : Layer) (v : Ans) : Label :=
  if layerNumber l = 0 then labelDec v else UpperModel.shortDec v

theorem tip_dec (l : Layer) (v : Ans) (j t f : BitVec 32) :
    valOf (tipRec l v j t f) = tipDec l v := by
  apply Fin.ext
  rw [valOf,tip_value,tipDec]
  split <;> rfl

theorem pair_dec (l : Layer) (H : Heap) (i j : ℕ) (v : Ans) (m : ℕ) (flag : BitVec 32) :
    valOf (pairRec l H i j v m flag) = labelDec v := Fin.ext (pair_value l H i j v m flag)

theorem pair_tag (l : Layer) (H : Heap) (i j : ℕ) (v : Ans) (m : ℕ) (flag : BitVec 32) :
    (pairRec l H i j v m flag).tag = color m (valOf (pairRec l H i j v m flag)) := by
  rw [pair_dec,color,shade,label_mod]
  rfl

theorem tip_modulus (l : Layer) (j : ℕ) (low : count l / 2 ≤ j) (hi : j < count l) :
    LogHeap.modulus l (j/2) = 1 := by
  cases l <;> simp only [LogHeap.modulus,LogHeap.schedule,count,choose] at low hi ⊢ <;>
    split_ifs <;> first | rfl | omega

theorem tip_tag (low : count l / 2 ≤ H.active) (hi : H.active < count l) (v : Ans)
    (lk f : BitVec 32) :
    tipLabel l H v = color (LogHeap.modulus l (H.active/2))
      (valOf (tipRec l v lk (tipLabel l H v) f)) := by
  have rem (x : Word) : rv64_remu x (divisor 1) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [rem_val (by decide : Fits 1),Nat.mod_one]
    rfl
  rw [tip_dec,tipLabel,TopHash.residue,color,shade,tip_modulus l _ low hi,rem,Nat.mod_one]
  rfl

theorem Shows.tip (a : Shows (LogHeap.modulus l (H.active/2)) H.top.recs xs)
    (low : count l / 2 ≤ H.active) (hi : H.active < count l) (fresh : tipDec l v ∉ xs) :
    firstTwin H.top.recs (v.extractLsb' 0 64) (Signer.Scan.Attached.Route.LowerCall.Tip.high l v) = none ∧
    Shows (LogHeap.modulus l (H.active/2)) (tipFrame l H v none).recs (xs ++ [tipDec l v]) := by
  let lk := (w H.top.recs.length).truncate 32
  let r := tipRec l v lk (tipLabel l H v) 0
  have eq : valOf r = tipDec l v := tip_dec _ _ _ _ _
  have next := a.snoc r (tip_tag low hi v lk 0)
  rw [eq] at next
  exact ⟨fresh_twin _ r (a.unique (by rw [eq]; exact fresh)),next⟩

theorem Shows.merge (a : Shows (LogHeap.modulus l (H.active/2)) H.top.recs xs)
    (i j : ℕ) (fresh : labelDec v ∉ xs) :
    firstTwin H.top.recs (v.extractLsb' 0 64) (TopHash.high v) = none ∧
    Shows (LogHeap.modulus l (H.active/2)) (matchedFrame l H i j v none).recs
      (xs ++ [labelDec v]) := by
  let r := pairRec l H i j v (LogHeap.modulus l (H.active/2)) 0
  have eq : valOf r = labelDec v := pair_dec _ _ _ _ _ _ _
  have next := a.snoc r (pair_tag _ _ _ _ _ _ _)
  rw [eq] at next
  exact ⟨fresh_twin _ r (a.unique (by rw [eq]; exact fresh)),next⟩

def Bounded (m : ℕ) (xs : List Label) : Prop :=
  ∀ b < m, (xs.filter (fun y => decide (shade m y = b))).length ≤ 256

theorem Shows.child (a : Shows (LogHeap.modulus l (H.active/2)) H.top.recs xs)
    (i j : ℕ) (child : H.active / 2 = 1) (fresh : labelDec v ∉ xs)
    (bound : Bounded (LogHeap.modulus l (H.active/2)) (xs ++ [labelDec v])) :
    Fresh l H v ∧ Shows (LogHeap.modulus l (H.active/2)) (appendedFrame l H i j v).recs
      (xs ++ [labelDec v]) := by
  let m := LogHeap.modulus l (H.active/2)
  have limits : 0 < m ∧ m ≤ 128 := by unfold m; rw [child]; exact modulus_root l
  have space := a.space (F := H.top) (labelDec v) limits.1 limits.2
    (bound _ (shade_lt _ limits.1))
  rw [shade,label_mod] at space
  refine ⟨⟨space,?_⟩,?_⟩
  · intro k hk _
    apply or_iff_not_imp_left.mpr
    intro lo hi
    apply fresh
    rw [← a.values]
    refine List.mem_map.mpr ⟨slot H.top.recs k,by rw [slot_eq hk]; exact List.getElem_mem _,?_⟩
    rw [← pair_dec l H i j v m 0]
    apply Fin.ext
    exact (value_eq (slot H.top.recs k) (pairRec l H i j v m 0)).mpr ⟨not_not.mp lo,hi⟩
  · have old : Shows m (oldRecs l H v) xs := by
      unfold oldRecs
      split
      · exact a
      · exact a.link _ _
    have next := old.snoc _ (pair_tag l H i j v m 0)
    rw [pair_dec] at next
    rw [appended_recs]
    exact next

#print axioms tip_dec
#print axioms pair_dec
#print axioms pair_tag
#print axioms tip_modulus
#print axioms tip_tag
#print axioms Shows.tip
#print axioms Shows.merge
#print axioms Shows.child
end Alias29.U2752.LogHeap.Logical.Upper
