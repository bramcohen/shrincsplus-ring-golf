import SignLogUpperRootLists2752

/-! See SignLogUpperModelParts2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

open Uniform2752.Digest (Place)
open UpperModel (Kit Atom Built AtPos combine full single double shortDec short_low firstAt twiceAt)
open OwnerModel (lhs rhs labelDec label_low)
open LowerFrames (leafIndex)
variable {p : Place} {Q : Type} {z : Q → Ans} {site : Fin 1024}

def Models (l : Layer) (j : ℕ) {s : UpperModel.Shape} {dec : Ans → Label}
    (K : Kit s dec) (name : K.Port ↪ Atom) : Prop :=
  ∀ {Q : Type} (z : Q → Ans) (e : K.Port ↪ Q) (I : Inputs) (p : Place) (h : Hash),
    Loaded l I p →
    (∀ x, z (e x) = h ((name x).query (load I) (layerNumber l) p)) →
    AtTree l I h z j (K.build e).tree

theorem tip_part (tip : count l / 2 ≤ j) (pos : 0 < n) (cap : capacity l j = n)
    (f : Fin n → Label) (nd : (List.ofFn f).Nodup)
    (read : ∀ (H : Heap) s, H.active = j → TipAt l I H s → ∀ k : Fin n,
      k.val = H.top.recs.length → f k = tipDec l (tipAnswerH l I h H)) :
    Part l I h j (List.ofFn f) := by
  apply Part.tip tip
  refine ⟨by rw [List.length_ofFn]; exact pos,by rw [List.length_ofFn,cap],nd,
    fun bad => (Nat.not_lt_of_le tip bad).elim,?_,?_⟩
  · intro H s eq a
    have room := a.room
    rw [eq,cap] at room
    rw [List.getElem?_ofFn,dif_pos room,read H s eq a _ rfl]
  · intro H s i k eq a
    have lt := a.join
    rw [eq] at lt
    exact (Nat.not_lt_of_le tip lt).elim

theorem site_leaf (a : TipAt l I H s) (eq : H.active = j)
    (idx : site.val = leafIndex l j) : leaf a = site := by
  apply Fin.ext
  change leafIndex l H.active = site.val
  rw [eq,idx]

theorem models_single (tip : count l / 2 ≤ j) (cap : capacity l j = 8)
    (idx : site.val = leafIndex l j) (zero : layerNumber l = 0) :
    Models l j single (firstAt (Nat.le_refl 8) site) := by
  intro Q z e I p h loaded read ys eval
  obtain ⟨rfl,nd⟩ := (TreeModel.singleTip_evalPhys_eq_some 8 e labelDec label_low z ys).mp eval
  apply tip_part tip (by decide : 0 < 8) cap _ nd
  intro H s eq a k len
  have nonce_eq : nonce a = UpperModel.nonce (Nat.le_refl 8) k := Fin.ext len.symm
  rw [tip_answer loaded a h,site_leaf a eq idx,nonce_eq]
  change labelDec (z (e k)) = _
  rw [read k,tipDec,if_pos zero,readTip]
  simp only [if_pos zero]
  rfl

theorem models_double (le : n ≤ 8) (pos : 0 < n) (tip : count l / 2 ≤ j)
    (cap : capacity l j = n) (idx : site.val = leafIndex l j) (nz : layerNumber l ≠ 0) :
    Models l j (double n) (twiceAt le site) := by
  intro Q z e I p h loaded read ys eval
  let pkt := fun (k : Fin n) (v : Ans) => rhs e (k,v)
  have inj : ∀ k j a b, pkt k a = pkt j b → k = j :=
    fun _ _ _ _ eq => congrArg Prod.fst ((rhs e).injective eq)
  have disj : ∀ k j a, lhs e k ≠ pkt j a := by
    intro k j v eq
    have bad : Sum.inl k = (Sum.inr (j,v) : Fin n ⊕ (Fin n × Ans)) := e.injective eq
    cases bad
  obtain ⟨rfl,nd⟩ := (TreeModel.doubleTip_evalPhys_eq_some n (lhs e) pkt inj disj
    shortDec short_low z ys).mp eval
  apply tip_part tip pos cap _ nd
  intro H s eq a k len
  have nonce_eq : nonce a = UpperModel.nonce le k := Fin.ext len.symm
  rw [tip_answer loaded a h,site_leaf a eq idx,nonce_eq]
  change shortDec (z (e (.inr (k,z (e (.inl k)))))) = _
  rw [read (.inl k),read (.inr (k,_)),tipDec,if_neg nz,readTip]
  simp only [if_neg nz]
  rfl

#print axioms tip_part
#print axioms site_leaf
#print axioms models_single
#print axioms models_double
end Alias29.U2752.LogHeap.Logical.Upper
