import Uniform2754ChainServiceSumNewCost

namespace Alias29.U2753.Leaf
open ShrincsGolf OracleComp OracleSpec Alias29.Contest
open Alias29.Images.FieldTree Uniform2753.Fold
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 130000
set_option maxRecDepth 3500
set_option pp.maxSteps 280

/-- A stored preimage and the chains for any later opening. No nonce
has been selected or hashed during this phase. -/
def bundle (l : Fin 4) (t lf : ℕ) (coefs : List ℕ) : Effect (List Node × Chains) := do
  let r ← recordTo (profile l) t lf (startOf coefs lf) (profile l).size
  return (r.1.drop ((profile l).plain+6),r.2)

def preview (l : Fin 4) (t lf : ℕ) (seed : BitVec 128) : Effect (List Node × Chains) := do
  let cs ← coefsM seed l t (lf/12)
  bundle l t lf cs

def preparedTip (l : Fin 4) (t lf n : ℕ) (seed : BitVec 128) : Effect (Node × Chains) := do
  let a ← preview l t lf seed
  let v ← tip l t lf n a.1
  return (v,a.2)

variable (h : Hash) (l : Fin 4) (t lf n : ℕ) (seed : BitVec 128)

theorem prepared_eq : evalWithAnswerFn h (preparedTip l t lf n seed) =
    evalWithAnswerFn h (recordTip l t lf n
      (startOf (evalWithAnswerFn h (coefsM seed l t (lf/12))) lf)) := by
  simp only [preparedTip,preview,bundle,recordTip,evalWithAnswerFn_bind,evalWithAnswerFn_pure]

theorem bundled_calls (cs : List ℕ) :
    calls h (bundle l t lf cs) = ∑ c ∈ Finset.range (profile l).size, (profile l).top c := by
  rw [bundle,calls_bind,recordTo_calls,calls_pure,Nat.add_zero]

private theorem size (s : ℕ → Node) (m : ℕ) :
    (evalWithAnswerFn h (recordTo (profile l) t lf s m)).1.length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [recordTo,evalWithAnswerFn_bind,evalWithAnswerFn_pure,
      List.length_append,ih,List.length_singleton]

theorem three (cs : List ℕ) :
    (evalWithAnswerFn h (bundle l t lf cs)).1.length = 3 := by
  simp only [bundle,evalWithAnswerFn_bind,evalWithAnswerFn_pure,List.length_drop,size,Row.size]
  omega

theorem preview_three : (evalWithAnswerFn h (preview l t lf seed)).1.length = 3 := by
  rw [preview,evalWithAnswerFn_bind,three]

theorem query_eval (q : Query) : evalWithAnswerFn h (Alias29.Contest.hQuery q) = h q := rfl

theorem read_tip (v : List Node) :
    evalWithAnswerFn h (tip l t lf n v) = project l
      (h (if dbl l then second l t lf n (h (first l t lf n v)) else first l t lf n v)) := by
  rw [tip,evalWithAnswerFn_bind,query_eval]
  cases dbl l <;> simp only [Bool.false_eq_true,ite_false,ite_true,evalWithAnswerFn_bind,
    evalWithAnswerFn_pure,query_eval] <;> rfl

variable (g : Hash)

theorem coef_eq (hs : ∀ k, h (wirePrfHt l t (lf/12) k seed) = g (wirePrfHt l t (lf/12) k seed)) :
    evalWithAnswerFn h (coefsM seed l t (lf/12)) = evalWithAnswerFn g (coefsM seed l t (lf/12)) := by
  let f := fun k => ShrincsGolfCandidate.S2795.Scheme.hQuery (wirePrfHt l t (lf/12) k seed)
  have e (a b : ℕ) : evalWithAnswerFn h (seqM f a b) = evalWithAnswerFn g (seqM f a b) := by
    induction a generalizing b with
    | zero => rfl
    | succ a ih =>
      rw [seqM,evalWithAnswerFn_bind,evalWithAnswerFn_bind,
          evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure,evalWithAnswerFn_pure]
      have eq : evalWithAnswerFn h (f b) = evalWithAnswerFn g (f b) := hs b
      rw [eq,ih]
  rw [coefsM,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure,evalWithAnswerFn_pure]
  exact congrArg (fun a => coefsOf (grpCoefs l (lf/12)) (joinAns a)) (e _ _)

theorem store_eq (q : ℕ → Node → Query) (hh : ∀ k v, h (q k v) = g (q k v))
    (k a : ℕ) (v : Node) :
    evalWithAnswerFn h (store q k a v) = evalWithAnswerFn g (store q k a v) := by
  induction a generalizing k v with
  | zero => rfl
  | succ a ih =>
    simp only [store,evalWithAnswerFn_bind,evalWithAnswerFn_pure,query_eval,hh,ih]

theorem record_eq (hh : ∀ c es k v, h (message (profile l) t lf c es k v) =
    g (message (profile l) t lf c es k v)) (s : ℕ → Node) (a : ℕ) :
    evalWithAnswerFn h (recordTo (profile l) t lf s a) =
    evalWithAnswerFn g (recordTo (profile l) t lf s a) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have atRow (es : List Node) := store_eq h g (message (profile l) t lf a es) (hh a es)
    simp only [recordTo,evalWithAnswerFn_bind,evalWithAnswerFn_pure,ih,atRow]

theorem preview_eq (hs : ∀ k, h (wirePrfHt l t (lf/12) k seed) = g (wirePrfHt l t (lf/12) k seed))
    (hh : ∀ c es k v, h (message (profile l) t lf c es k v) =
    g (message (profile l) t lf c es k v)) :
    evalWithAnswerFn h (preview l t lf seed) = evalWithAnswerFn g (preview l t lf seed) := by
  simp only [preview,bundle,evalWithAnswerFn_bind,evalWithAnswerFn_pure,
    coef_eq h l t lf seed g hs,record_eq h l t lf g hh]

#print axioms prepared_eq
#print axioms bundled_calls
#print axioms preview_three
#print axioms read_tip
#print axioms preview_eq
end
end Alias29.U2753.Leaf

namespace Uniform2753.Service.Machine.Nonce
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree Alias29.U2753
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000

/-- Cached preimage. Nonce insertion never alters the cache itself. -/
def Saved (s : MachineState) (l : Fin 4) (t lf : ℕ) (es : List FieldTree.Node) : Prop :=
  ∀ j < 8, s.getMem (BitVec.ofNat 64 (0x70000+64*lf+8*j)) =
    unpackWord (Leaf.first l t lf 0 es).2 j

variable {l : Fin 4} {s u : MachineState} {t lf : ℕ} {es : List FieldTree.Node}

theorem header (l : Fin 4) (t lf n : ℕ) (es : List FieldTree.Node) :
    unpackWord (Leaf.first l t lf n es).2 0 = packHdr0 0 1 l lf 0 n (hiMaskOf es) := by
  rw [Leaf.first,wireCircuit,query_word _ _ _ (by decide : 0 < 8*1)]
  rfl

theorem tree (l : Fin 4) (t lf n : ℕ) (es : List FieldTree.Node) :
    unpackWord (Leaf.first l t lf n es).2 1 = BitVec.ofNat 64 t := by
  rw [Leaf.first,wireCircuit,query_word _ _ _ (by decide : 1 < 8*1)]
  rfl

theorem payload (l : Fin 4) (t lf n : ℕ) (es : List FieldTree.Node)
    (j : ℕ) (lo : 2 ≤ j) (hi : j < 8) :
    unpackWord (Leaf.first l t lf n es).2 j = nodesPayloadWord es (j-2) := by
  rw [Leaf.first,wireCircuit,query_word _ _ _ (show j < 8*1 from hi),
      if_neg (show j ≠ 0 by omega),if_neg (show j ≠ 1 by omega)]

theorem save (hd : s.getMem (BitVec.ofNat 64 (0x70000+64*lf)) = packHdr0 0 1 l lf 0 0 (hiMaskOf es))
    (tr : s.getMem (BitVec.ofNat 64 (0x70000+64*lf+8)) = BitVec.ofNat 64 t)
    (p : ∀ j < 6, s.getMem (BitVec.ofNat 64 (0x70000+64*lf+16+8*j)) = nodesPayloadWord es j) :
    Saved s l t lf es := by
  intro j hj
  match j with
  | 0 => rw [header]; exact hd
  | 1 => rw [tree]; exact tr
  | j+2 =>
    rw [payload _ _ _ _ _ _ (by omega) hj,
        show 0x70000+64*lf+8*(j+2) = 0x70000+64*lf+16+8*j by omega]
    exact p _ (by omega)

theorem Saved.keep (a : Saved s l t lf es) (b : lf < 1024)
    (r : ∀ q : Word, 0x70000 ≤ q.toNat → q.toNat < 0x80000 → u.getMem q = s.getMem q) :
    Saved u l t lf es := by
  intro j hj
  rw [r _ (by rw [BitVec.toNat_ofNat];omega) (by rw [BitVec.toNat_ofNat];omega)]
  exact a j hj

theorem insert (l : Fin 4) (lf mask : ℕ) {n : ℕ} (hn : n < 128) :
    packHdr0 0 1 l lf 0 0 mask ||| (BitVec.ofNat 64 n <<< 33) = packHdr0 0 1 l lf 0 n mask := by
  have a (k : ℕ) : packHdr0 0 1 l lf 0 k mask =
      packHdr0 0 1 l lf 0 k 0 ||| (BitVec.ofNat 64 (mask % 2^24) <<< 40) := by
    rw [packHdr0_or_hiMask _ _ _ _ _ _ (Nat.mod_lt _ (by decide))]
    simp only [packHdr0,Nat.mod_mod]
  rw [a 0,a n,BitVec.or_assoc,BitVec.or_comm (BitVec.ofNat 64 (mask % 2^24) <<< 40),
      ←BitVec.or_assoc,packHdr0_or_step _ _ _ _ _ hn]

theorem Saved.loaded (a : Saved s l t lf es) {n : ℕ} (hn : n < 128) (j : ℕ) (hj : j < 8) :
    let w := s.getMem (BitVec.ofNat 64 (0x70000+64*lf+8*j))
    (if j=0 then w ||| (BitVec.ofNat 64 n <<< 33) else w) = unpackWord (Leaf.first l t lf n es).2 j := by
  dsimp only
  rw [a j hj]
  match j with
  | 0 => rw [if_pos rfl,header,header,insert _ _ _ hn]
  | 1 => rw [if_neg (by decide),tree,tree]
  | j+2 => rw [if_neg (by omega),payload _ _ _ _ _ _ (by omega) hj,payload _ _ _ _ _ _ (by omega) hj]

set_option maxHeartbeats 1550000
private theorem repeatNat (x t : ℕ) (small : x < 2^40) :
    ((BitVec.ofNat 64 (x+t*2^40) <<< 24) >>> 24) + 1024#64 + 1024#64 =
      BitVec.ofNat 64 (x+2048) := by
  have clear : ((BitVec.ofNat 64 (x+t*2^40) <<< 24) >>> 24) = BitVec.ofNat 64 x := by
    apply BitVec.eq_of_toNat_eq
    rw [ShrincsGolfCandidate.S2795.Machine.Base.bv_shl_shr_toNat _ 24 (by decide)]
    change (BitVec.ofNat 64 (x+t*2^40)).toNat % 2^40 = _
    rw [BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide)),
        Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show x < 2^64 from small.trans (by decide))]
  rw [clear,show x+2048=x+1024+1024 by omega,BitVec.ofNat_add,BitVec.ofNat_add] <;> rfl

theorem repeatHeader (l : Fin 4) (lf n mask : ℕ) :
    ((packHdr0 0 1 l lf 0 n mask <<< 24) >>> 24) + 1024#64 + 1024#64 =
    packHdr0 0 9 l lf 0 n 0 := by
  let x := 256 + l.val%16*2^12 + lf%4096*2^16 + n%128*2^33
  have small : x < 2^40 := by
    have bound (u v w : ℕ) (i : u < 16) (j : v < 4096) (k : w < 128) :
        256 + u * 2^12 + v * 2^16 + w * 2^33 < 2^40 := by omega
    exact bound _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have a : packHdr0 0 1 l lf 0 n mask = BitVec.ofNat 64 (x+mask%2^24*2^40) := by
    unfold packHdr0
    exact congrArg (BitVec.ofNat 64) (by unfold x; omega)
  have b : packHdr0 0 9 l lf 0 n 0 = BitVec.ofNat 64 (x+2048) := by
    unfold packHdr0
    exact congrArg (BitVec.ofNat 64) (by unfold x; omega)
  rw [a,b,repeatNat x _ small]

theorem headerLayer (l : Fin 4) (lf n mask : ℕ) :
    ((packHdr0 0 1 l lf 0 n mask >>> 12) &&& 3#64) = BitVec.ofNat 64 l.val := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have a (x : ℕ) : x &&& (3#64).toNat = x % 4 := Nat.and_two_pow_sub_one_eq_mod x 2
  rw [a]
  let r := n%128 + mask%2^24*128
  let u := lf%4096 + r * 131072
  have eq : packHdr0 0 1 l lf 0 n mask = BitVec.ofNat 64 (256 + (l.val+u*16)*4096) := by
    unfold packHdr0
    rw [Nat.mod_eq_of_lt (show l.val < 16 by omega)]
    apply congrArg (BitVec.ofNat 64)
    unfold u r
    ring
  rw [eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  have short (x : ℕ) : (x%2^64) / 2^12 % 4 = x / 2^12 % 4 := by
    rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (show 2^12*4 ∣ 2^64 by decide),
        Nat.mod_mul_right_div_self]
  rw [short]
  have := l.isLt
  omega

#print axioms save
#print axioms Saved.loaded
#print axioms repeatHeader
#print axioms headerLayer
end
end Uniform2753.Service.Machine.Nonce
