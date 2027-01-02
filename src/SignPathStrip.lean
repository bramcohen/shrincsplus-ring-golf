import SignPathModuli

/-! Each path routine returns a strip of two-word fields. An earlier
strip is retained across the following path routine. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open HT3 (word dst encoded)
open Lower (Layer Pairs)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def words (s : MachineState) (a : Word) := (s.getMem a,s.getMem (a+8))
def enc (k : Fin 4) (i : Fin 36) (x : Word × Word) :=
  encoded x.1 x.2 (word (Wire.pathMod k i))

def topNode (p : Place) (s : MachineState) (q : Nat) :=
  words s (HT3.ptr (HT3.sibling p.2.2.2.val (topCount (profile p)-(q+1)+1)))
def lowerNode (p : Place) (l : Layer) (ps : Pairs) (s : MachineState) (q : Nat) :=
  words s (Lower.sibling l (row p l) (count (profile p) l-(q+1)+1) ps)
def ownerNode (k : Fin 4) (r : Nat) (ps : Pairs) (s : MachineState) (q : Nat) :=
  words s (OwnerPath.sibling r (OwnerPath.top (owner k)-q) ps)

variable {s t u : MachineState} {k : Fin 4} {p : Place} {q n m r : Nat}
  {ps : Pairs} {l : Layer}

theorem top_strip (table : PathData.Table s) (out : HT3.Output p.2.2.2.val s t)
    (hq : q < topCount (profile p)) :
    words t (addr (slot q)) = enc (profile p) (slot q) (topNode p s q) := by
  have lim : q < 7 := lt_of_lt_of_le hq (Nat.sub_le _ _)
  have strip := out.strip
  unfold HT3.Strip at strip
  rw [top_count, Nat.zero_add] at strip
  have eq := strip q (Nat.zero_le q) hq
  rw [dst_eq (by omega), HT3.record, top_modulus table hq] at eq
  exact eq

theorem lower_strip (table : PathData.Table s)
    (out : Lower.Output l (row p l) (start (profile p) l) ps s t)
    (hq : q < count (profile p) l) :
    let i := slot (start (profile p) l + q)
    words t (addr i) = enc (profile p) i (lowerNode p l ps s q) := by
  have lim := room (profile p) l
  have strip := out.strip
  unfold Lower.Strip at strip
  rw [lower_count] at strip
  have eq := strip q hq
  rw [dst_eq (by omega), Nat.zero_add, Lower.record, lower_modulus table hq] at eq
  exact eq

theorem owner_strip (out : OwnerPath.Output (owner k) r (ownerStart k) ps s t)
    (hq : q ≤ OwnerPath.top (owner k)) :
    let i := slot (ownerStart k + q)
    words t (addr i) = enc k i (ownerNode k r ps s q) := by
  have endEq := total k
  unfold OwnerPath.height at endEq
  have h6 : q < 6 := by have := OwnerPath.bound (owner k); omega
  obtain ⟨_,lim,power⟩ := OwnerPath.mod_bounds (owner k) q
  have natEq : (word (OwnerPath.modulus (owner k) q)).toNat = OwnerPath.modulus (owner k) q :=
    Nat.mod_eq_of_lt (by omega)
  have eq := out.strip q hq
  rw [dst_eq (by omega), Nat.zero_add, OwnerPath.record] at eq
  dsimp only [enc,ownerNode,words,encoded,HT3.quotient,HT3.upper]
  rw [owner_alignment k ⟨q,h6⟩ hq,if_pos power,if_pos power,natEq]
  exact eq

/-- Equality of just the already-written path words. -/
def Keeps (n : Nat) (s t : MachineState) := ∀ j, j < n →
  words t (addr (slot j)) = words s (addr (slot j))

theorem Keeps.trans (first : Keeps n s t) (later : Keeps m t u) (h : n ≤ m) :
    Keeps n s u := fun j hj => (later j (lt_of_lt_of_le hj h)).trans (first j hj)

private theorem earlier (hn : n ≤ 32) (hq : q < n) (x : Word)
    (hx : x = addr (slot q) ∨ x = addr (slot q)+8) :
    (dst n).toNat ≤ x.toNat ∧ 0x70de0 ≤ x.toNat := by
  rw [← dst_eq (by omega)] at hx
  have d := Lower.dst_nat hn
  have e := Lower.dst_nat (k := q+1) (by omega)
  rcases hx with rfl|rfl
  · omega
  · rw [BitVec.toNat_add,e,show (8 : Word).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega : 0x710e0 - 24*(q+1) + 8 < 2^64)]
    omega

theorem lower_keeps (out : Lower.Output l r n ps s t) (hn : n ≤ 32) : Keeps n s t := by
  intro j hj
  have keep (x : Word) (hx : x = addr (slot j) ∨ x = addr (slot j)+8) : t.getMem x = s.getMem x := by
    obtain ⟨le,lo⟩ := earlier hn hj x hx
    apply out.frame x
    refine ⟨.inr le, ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl) <;> cases l <;> exact absurd lo (by decide)
  exact Prod.ext (keep _ (.inl rfl)) (keep _ (.inr rfl))

theorem owner_keeps (out : OwnerPath.Output (owner k) r (ownerStart k) ps s t) :
    Keeps (ownerStart k) s t := by
  intro j hj
  have keep (x : Word) (hx : x = addr (slot j) ∨ x = addr (slot j)+8) : t.getMem x = s.getMem x := by
    obtain ⟨le,lo⟩ := earlier (owner_room k) hj x hx
    exact out.frame x (by rintro rfl; exact absurd lo (by decide))
      (OwnerPath.untouched_of_outside (by rw [total]; decide) x (.inr le))
  exact Prod.ext (keep _ (.inl rfl)) (keep _ (.inr rfl))

end Alias29.U2752.Signer.Scan.PathWire
