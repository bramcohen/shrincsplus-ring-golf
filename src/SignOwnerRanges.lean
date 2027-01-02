import SignOwnerWinning

/-! Build the fixed part of the wire signature from numeric field
bounds on the selected offer inputs. -/
namespace Alias29.U2752.Signer.Scan.OwnerFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open OwnerCodec (Head tip)
open Lower (Pairs)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000

/-- The opening replacements take precedence over existing triples. -/
def input (r : Nat) (p : Pairs) (s : MachineState) (a : BitVec 256) (i : Nat) :=
  ((expected (tip r p s) a i).getD (PackValue.triple s.mem i)).toNat

structure Ranges (v : Nat → Nat) : Prop where
  salt : v 0 < 2^92
  guard : v 1 < 2^121 * 135
  marks : ∀ j : Fin 131, v (2+j.val) < 2^121 * 131
  lastTip : v 133 < 2^120 * 262
  leafNonce : ∀ j : Fin 4, v (134+j.val) < Wire.leafNonceR j
  ringNonce : v 138 < 5
  top : v 139 < 2^62 * 190214365
  leaf : ∀ j : Fin 4, v (140+j.val) < 2^(Wire.leafW j) * Wire.leafH j

variable {s : MachineState} {p : Pairs} {r : Nat} {a : BitVec 256} {v : Nat → Nat}

def Ranges.head (h : Ranges v) : Head :=
  ⟨⟨v 0,h.salt⟩,⟨v 1,h.guard⟩,fun j => ⟨v (2+j.val),h.marks j⟩,
    ⟨v 133,h.lastTip⟩,fun j => ⟨v (134+j.val),h.leafNonce j⟩,
    ⟨v 138,h.ringNonce⟩,⟨v 139,h.top⟩,fun j => ⟨v (140+j.val),h.leaf j⟩⟩

private def slice (x : Nat → Nat) (base n : Nat) :=
  List.ofFn (fun i : Fin n => x (base+i.val))

private theorem one (x : Nat → Nat) (b n : Nat) :
    slice x b (n+1) = x b :: slice x (b+1) n := by
  simp only [slice,List.ofFn_succ,Fin.val_zero,Fin.val_succ,Nat.add_zero,
    Nat.add_succ,Nat.succ_add]

private theorem join (x : Nat → Nat) (b m n : Nat) :
    slice x b (m+n) = slice x b m ++ slice x (b+m) n := by
  simp only [slice,List.ofFn_add,Fin.val_castLE,Fin.val_natAdd,Nat.add_assoc]

theorem Ranges.values (h : Ranges v) :
    h.head.values = List.ofFn (fun i : Fin 144 => v i.val) := by
  have eq : h.head.values = slice v 0 144 := by
    rw [one v 0 143,one v 1 142,join v 2 131 11,one v 133 10,
      join v 134 4 6,one v 138 5,one v 139 4]
    rfl
  simpa only [slice,Nat.zero_add] using eq

theorem Ranges.fields (h : Ranges v) {k : Fin 4} (ys : OwnerCodec.Path k) :
    Wire.fields (h.head.attach ys) =
      List.ofFn (fun i : Fin 144 => v i.val) ++ List.ofFn (fun i => (ys i).val) := by
  rw [← h.values]
  simp only [Wire.fields,Head.attach,Head.values,List.cons_append,List.append_assoc]

theorem Ranges.winning (h : Ranges (input r p s a)) : Winning h.head r p s a := by
  intro i hi
  simp only [h.values,List.getElem_ofFn,input]

/-- The arithmetic bounds use the verifier's low widths and high radices. -/
def capacity (k : Fin 4) (i : Nat) :=
  let m := (Wire.layout k).getD i (0,0)
  2^m.1 * m.2

private theorem positions : ∀ k : Fin 4,
    capacity k 0 = 2^92 ∧ capacity k 1 = 2^121 * 135 ∧
    capacity k 133 = 2^120 * 262 ∧
    (∀ j : Fin 4, capacity k (134+j.val) = Wire.leafNonceR j) ∧
    capacity k 138 = 5 ∧ capacity k 139 = 2^62 * 190214365 ∧
    ∀ j : Fin 4, capacity k (140+j.val) = 2^(Wire.leafW j) * Wire.leafH j := by
  decide +kernel

theorem nonce_capacity (k : Fin 4) : capacity k 138 = 5 := (positions k).2.2.2.2.1

theorem mark_capacity (k : Fin 4) (j : Fin 131) :
    capacity k (2+j.val) = 2^121 * 131 := by
  rw [capacity,Wire.layout,show 2+j.val = j.val+1+1 by omega,
    List.getD_cons_succ,List.getD_cons_succ,List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [List.length_ofFn]; exact j.isLt),
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt), List.getElem_ofFn]
  rfl

theorem Ranges.of_layout (k : Fin 4) (ok : ∀ i, i < 144 → v i < capacity k i) : Ranges v := by
  obtain ⟨salt,guard,last,nonce,ring,top,leaf⟩ := positions k
  exact ⟨(ok 0 (by decide)).trans_eq salt,(ok 1 (by decide)).trans_eq guard,
    fun j => (ok _ (by omega : 2+j.val < 144)).trans_eq (mark_capacity k j),
    (ok 133 (by decide)).trans_eq last,
    fun j => (ok _ (by omega : 134+j.val < 144)).trans_eq (nonce j),
    (ok 138 (by decide)).trans_eq ring,(ok 139 (by decide)).trans_eq top,
    fun j => (ok _ (by omega : 140+j.val < 144)).trans_eq (leaf j)⟩

end Alias29.U2752.Signer.Scan.OwnerFinish
