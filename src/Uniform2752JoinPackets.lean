import Alias29Query

/-! Producer classes for the one-block hypertree table. Reserve both
siblings with every possible payload, including unused packets. -/

namespace Uniform2752.JoinPackets
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Wire (query_word unpackWord mkQuery)
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option Elab.async false

abbrev PacketWord := BitVec 64
abbrev Body := Fin 8 × Fin 8 × (Fin 6 → PacketWord)

structure Producer where
  kind : Fin 16
  layer : Fin 4
  index : Fin 1024
  level : Fin 10
  tree : PacketWord

def header (p : Producer) (b : Body) : ℕ :=
  256 * (p.kind.val + 16 * (p.layer.val + 16 * (p.index.val +
    4096 * (p.level.val + 32 * (b.1.val + 128 * b.2.1.val)))))

private theorem digits {a b c d k : ℕ} (ha : a < k) (hc : c < k)
    (h : a + k*b = c + k*d) : a = c ∧ b = d := by
  have e := congrArg (fun x => x % k) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at e
  subst c
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) (Nat.add_left_cancel h)⟩

theorem fits (p : Producer) (b : Body) : header p b < 2^64 := by
  unfold header
  omega

def words (p : Producer) (b : Body) : ℕ → PacketWord
  | 0 => .ofNat 64 (header p b)
  | 1 => p.tree
  | j+2 => if h : j < 6 then b.2.2 ⟨j,h⟩ else 0

def packet (p : Producer) (b : Body) : BitVec 512 :=
  (mkQuery 1 le_rfl (words p b)).2

theorem wire (p : Producer) (b : Body) (j : ℕ) (hj : j < 8) :
    unpackWord (packet p b) j = words p b j :=
  query_word 1 le_rfl (words p b) hj

theorem fields {p q : Producer} {b c : Body} (h : packet p b = packet q c) :
    p = q ∧ b = c := by
  have w (j : ℕ) (hj : j < 8) : words p b j = words q c j := by
    rw [← wire p b j hj, ← wire q c j hj]
    exact congrArg (fun v : BitVec 512 => unpackWord v j) h
  have e := congrArg BitVec.toNat (w 0 (by decide))
  simp only [words, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fits p b),
    Nat.mod_eq_of_lt (fits q c)] at e
  have pay : b.2.2 = c.2.2 := by
    funext i
    simpa only [words, dif_pos i.isLt] using w (i.val+2) (Nat.add_lt_add_right i.isLt 2)
  have t : p.tree = q.tree := w 1 (by decide)
  unfold header at e
  have e0 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 256) e
  obtain ⟨hk,e1⟩ := digits p.kind.isLt q.kind.isLt e0
  obtain ⟨hl,e2⟩ := digits (k := 16)
    (Nat.lt_trans p.layer.isLt (by decide)) (Nat.lt_trans q.layer.isLt (by decide)) e1
  obtain ⟨hi,e3⟩ := digits (k := 4096)
    (Nat.lt_trans p.index.isLt (by decide)) (Nat.lt_trans q.index.isLt (by decide)) e2
  obtain ⟨hv,e4⟩ := digits (k := 32)
    (Nat.lt_trans p.level.isLt (by decide)) (Nat.lt_trans q.level.isLt (by decide)) e3
  obtain ⟨hn,hm⟩ := digits (k := 128)
    (Nat.lt_trans b.1.isLt (by decide)) (Nat.lt_trans c.1.isLt (by decide)) e4
  constructor
  · cases p
    cases q
    rw [Producer.mk.injEq]
    exact ⟨Fin.ext hk, Fin.ext hl, Fin.ext hi, Fin.ext hv, t⟩
  · exact Prod.ext (Fin.ext hn) (Prod.ext (Fin.ext hm) pay)

abbrev Slot := Bool × Body

def pool (p : Bool ↪ Producer) : Slot ↪ BitVec 512 where
  toFun a := packet (p a.1) a.2
  inj' _ _ h := Prod.ext (p.injective (fields h).1) (fields h).2

theorem outside {p : Bool ↪ Producer} {q : Producer}
    (miss : ∀ s, q ≠ p s) (b : Body) : packet q b ∉ Set.range (pool p) := by
  rintro ⟨a,h⟩
  exact miss a.1 (fields (show packet q b = packet (p a.1) a.2 from h.symm)).1

/-- A doubled tip keeps the nonce even if the first replies agree. -/
def second (n : Fin 8) (x : BitVec 256) : Body :=
  (n,0,fun i => if i.val < 4 then x.extractLsb' (64*i.val) 64 else 0)

theorem nonce {p q : Producer} {b c : Body} (h : packet p b = packet q c) :
    b.1 = c.1 := congrArg Prod.fst (fields h).2

abbrev Node := PacketWord × PacketWord

def pair (x y : Node) : Body :=
  (0,0,fun i => match i.val with
    | 0 => x.1
    | 1 => x.2
    | 2 => y.1
    | 3 => y.2
    | _ => 0)

theorem ordered {p q : Producer} {x y u v : Node}
    (h : packet p (pair x y) = packet q (pair u v)) : x = u ∧ y = v := by
  have e (i : Fin 6) := congrArg (fun b : Body => b.2.2 i) (fields h).2
  exact ⟨Prod.ext (e 0) (e 1), Prod.ext (e 2) (e 3)⟩

#print axioms fields
#print axioms outside
#print axioms ordered
end Uniform2752.JoinPackets
