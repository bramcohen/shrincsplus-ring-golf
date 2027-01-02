import ReaderLinkExceptions2752

/-! ReaderLinkSelected2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open _root_.Alias29.U2752.Verifier.Leaf (Packet)
open _root_.Alias29.U2752.PacketClassifier
open _root_.Alias29.U2752
open _root_.Alias29.Images
open ShrincsGolfCandidate.S2795.Wire

private theorem node_ext {a b : Startup.Node}
    (lo : Startup.nodeLo0 a = Startup.nodeLo0 b)
    (hi : Startup.nodeLo1 a = Startup.nodeLo1 b) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have low := congrArg BitVec.toNat lo
  have high := congrArg BitVec.toNat hi
  simp only [Startup.nodeLo0, Startup.nodeLo1, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one] at low high
  have ha := a.isLt
  have hb := b.isLt
  omega

private theorem word_agree {w v : ℕ → BitVec 64}
    (eq : mkQuery 1 le_rfl w = mkQuery 1 le_rfl v) (j : ℕ) (hj : j < 8 * 1) :
    w j = v j := by
  rw [← query_word 1 le_rfl w hj, ← query_word 1 le_rfl v hj, eq]

theorem merge_injective : Function.Injective Pk.merge := by
  intro p r eq
  unfold Pk.merge at eq
  have same := word_agree eq
  exact Prod.ext (node_ext (same 2 (by decide)) (same 3 (by decide)))
    (node_ext (same 4 (by decide)) (same 5 (by decide)))

namespace Records
variable (R : Records) {read : Fin N → Query → BitVec 256 → Prop}

def slot (p : Packet) := R.first p.layer.val p.tree.toNat (p.leaf % 4096) p.nonce.val

theorem selected_order (off : ¬ R.Exception read) (p : Packet) (x y : BitVec 256)
    (v : Fin (2^128)) (width : LeafAnswer.width p.layer = 119)
    (sel : R.node p.layer.val p.tree.toNat (p.leaf % 4096) = some (BitVec.ofNat 129 v.val))
    (low : (LeafAnswer.node p.layer y).toNat % 2^128 = v.val)
    (first : (R.slot p = some p.query ∧ x = R.W p.query) ∨ ∃ i, read i p.query x)
    (second : (∃ q, R.slot p = some q ∧ step q (R.W q) = some (p.repeatQuery x)) ∨
      ∃ j, read j (p.repeatQuery x) y) :
    (R.slot p = some p.query ∧ x = R.W p.query) ∨
    ∃ i j, i < j ∧ read i p.query x ∧ read j (p.repeatQuery x) y := by
  rcases first with fixed | ⟨i,ri⟩
  · exact .inl fixed
  rcases second with ⟨q,hq,go⟩ | ⟨j,rj⟩
  · have hit : R.prescribed p.query = some (R.W q).toFin := by
      rw [R.leaf_prescribed]
      unfold slot at hq
      simp only [hq, Option.map_some]
    exact (off (.inl ⟨i,p.query,x,ri,
      R.successor_match _ _ _ _ _ hit (leaf_steps p x y).1 go⟩)).elim
  · have bound := LeafAnswer.bound p.layer y
    have fits : (LeafAnswer.node p.layer y).toNat < 2^128 := by
      rw [LeafAnswer.node_nat]
      exact bound.1.trans bound.2
    have eq : LeafAnswer.node p.layer y = BitVec.ofNat 129 v.val := by
      apply BitVec.eq_of_toNat_eq
      rw [Nat.mod_eq_of_lt fits] at low
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show v.val < 2^129 by have := v.isLt; omega)]
      exact low
    refine .inr ⟨i,j,?_,ri,rj⟩
    by_contra h
    exact off (.inr (.inl ⟨i,j,p,x,y,_,ri,rj,h,width,sel,eq⟩))

theorem selected_pair (off : ¬ R.Exception read) (p : Startup.Node × Startup.Node)
    (x y z : BitVec 256) (eq : Pk.pkRootOf p z = Pk.pkRootOf R.pair R.keyC)
    (first : Pk.merge p = Pk.merge R.pair ∨ ∃ i, read i (Pk.merge p) x)
    (second : Pk.repeatQ 0 x = Pk.repeatQ 0 R.keyA ∨ ∃ j, read j (Pk.repeatQ 0 x) y)
    (third : Pk.repeatQ 1 y = Pk.repeatQ 1 R.keyB ∨ ∃ k, read k (Pk.repeatQ 1 y) z) :
    p = R.pair ∨ ∃ i j k, i < j ∧ j < k ∧ read i (Pk.merge p) x ∧
      read j (Pk.repeatQ 0 x) y ∧ read k (Pk.repeatQ 1 y) z := by
  rcases first with fixed | ⟨i,ri⟩
  · exact .inl (merge_injective fixed)
  have sub := pk_steps p x y z
  have gen := pk_steps R.pair R.keyA R.keyB R.keyC
  have pres := R.key_prescribed p x
  rcases second with same | ⟨j,rj⟩
  · have go := gen.1
    rw [← same] at go
    exact (off (.inl ⟨i,_,_,ri,R.successor_match _ _ _ _ _ pres.1 sub.1 go⟩)).elim
  rcases third with same | ⟨k,rk⟩
  · have go := gen.2.1
    rw [← same] at go
    exact (off (.inl ⟨j,_,_,rj,R.successor_match _ _ _ _ _ pres.2 sub.2.1 go⟩)).elim
  have ord : i < j ∧ j < k := by
    by_contra h
    exact off (.inr (.inr ⟨i,j,k,p,x,y,z,ri,rj,rk,h,eq⟩))
  exact .inr ⟨i,j,k,ord.1,ord.2,ri,rj,rk⟩

#print axioms word_agree
#print axioms node_ext
#print axioms merge_injective
#print axioms selected_order
#print axioms selected_pair
end Records
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
