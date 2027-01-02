import Alias29ContactsPairGather
namespace Alias29.PairLite
def get (u b e l : Nat) (i o : Bool) (a : Nat) :=
  matrix u b e l (2^160) (2^1120) (6-e-l) i o a
def trio (p q r : Nat) (a : Nat) := if a=0 then p else if a=1 then q else r
def agrees (u b e l : Nat) (i o : Bool) (f : Nat → Nat) :=
  get u b e l i o 0 = f 0 ∧ get u b e l i o 1 = f 1 ∧ get u b e l i o 2 = f 2
instance (u b e l : Nat) (i o : Bool) (f : Nat → Nat) : Decidable (agrees u b e l i o f) := by
  unfold agrees;infer_instance
abbrev Pkt := Bool → Bool → Nat → Nat
theorem okG (u b e l : Nat) (p : Pkt)
    (h : ∀ i o : Bool, agrees u b e l i o (p i o) := by intro i o; cases i <;> cases o <;> decide +kernel) :
    ∀ i o : Bool, agrees u b e l i o (p i o) := h
def sh1 (p0 : Pkt) : Nat → Pkt | 0 => p0 | _ => fun _ _ _ => 0
def sh2 (p0 p1 : Pkt) : Nat → Pkt | 0 => p0 | l+1 => sh1 p1 l
def sh3 (p0 p1 p2 : Pkt) : Nat → Pkt | 0 => p0 | l+1 => sh2 p1 p2 l
def sh4 (p0 p1 p2 p3 : Pkt) : Nat → Pkt | 0 => p0 | l+1 => sh3 p1 p2 p3 l
def sh5 (p0 p1 p2 p3 p4 : Pkt) : Nat → Pkt | 0 => p0 | l+1 => sh4 p1 p2 p3 p4 l
def sh6 (p0 p1 p2 p3 p4 p5 : Pkt) : Nat → Pkt | 0 => p0 | l+1 => sh5 p1 p2 p3 p4 p5 l
def sh7 (p0 p1 p2 p3 p4 p5 p6 : Pkt) : Nat → Pkt | 0 => p0 | l+1 => sh6 p1 p2 p3 p4 p5 p6 l
theorem sh1_ok {u b e : Nat} {p0 : Pkt}
    (h0 : ∀ i o, agrees u b e 0 i o (p0 i o))
    (l : Nat) (hl : l ≤ 0) (i o : Bool) : agrees u b e l i o (sh1 p0 l i o) := by
  cases l; exact h0 i o; omega
theorem sh2_ok {u b e : Nat} {p0 p1 : Pkt}
    (h0 : ∀ i o, agrees u b e 0 i o (p0 i o)) (h1 : ∀ i o, agrees u b e 1 i o (p1 i o))
    (l : Nat) (hl : l ≤ 1) (i o : Bool) : agrees u b e l i o (sh2 p0 p1 l i o) := by
  cases l; exact h0 i o; rename_i l; cases l; exact h1 i o; omega
theorem sh3_ok {u b e : Nat} {p0 p1 p2 : Pkt}
    (h0 : ∀ i o, agrees u b e 0 i o (p0 i o)) (h1 : ∀ i o, agrees u b e 1 i o (p1 i o))
    (h2 : ∀ i o, agrees u b e 2 i o (p2 i o))
    (l : Nat) (hl : l ≤ 2) (i o : Bool) : agrees u b e l i o (sh3 p0 p1 p2 l i o) := by
  cases l; exact h0 i o; rename_i l; cases l; exact h1 i o; rename_i l; cases l; exact h2 i o; omega
theorem sh4_ok {u b e : Nat} {p0 p1 p2 p3 : Pkt}
    (h0 : ∀ i o, agrees u b e 0 i o (p0 i o)) (h1 : ∀ i o, agrees u b e 1 i o (p1 i o))
    (h2 : ∀ i o, agrees u b e 2 i o (p2 i o)) (h3 : ∀ i o, agrees u b e 3 i o (p3 i o))
    (l : Nat) (hl : l ≤ 3) (i o : Bool) : agrees u b e l i o (sh4 p0 p1 p2 p3 l i o) := by
  cases l; exact h0 i o; rename_i l; cases l; exact h1 i o; rename_i l
  cases l; exact h2 i o; rename_i l; cases l; exact h3 i o; omega
theorem sh5_ok {u b e : Nat} {p0 p1 p2 p3 p4 : Pkt}
    (h0 : ∀ i o, agrees u b e 0 i o (p0 i o)) (h1 : ∀ i o, agrees u b e 1 i o (p1 i o))
    (h2 : ∀ i o, agrees u b e 2 i o (p2 i o)) (h3 : ∀ i o, agrees u b e 3 i o (p3 i o))
    (h4 : ∀ i o, agrees u b e 4 i o (p4 i o))
    (l : Nat) (hl : l ≤ 4) (i o : Bool) : agrees u b e l i o (sh5 p0 p1 p2 p3 p4 l i o) := by
  cases l; exact h0 i o; rename_i l; cases l; exact h1 i o; rename_i l
  cases l; exact h2 i o; rename_i l; cases l; exact h3 i o; rename_i l; cases l; exact h4 i o; omega
theorem sh6_ok {u b e : Nat} {p0 p1 p2 p3 p4 p5 : Pkt}
    (h0 : ∀ i o, agrees u b e 0 i o (p0 i o)) (h1 : ∀ i o, agrees u b e 1 i o (p1 i o))
    (h2 : ∀ i o, agrees u b e 2 i o (p2 i o)) (h3 : ∀ i o, agrees u b e 3 i o (p3 i o))
    (h4 : ∀ i o, agrees u b e 4 i o (p4 i o)) (h5 : ∀ i o, agrees u b e 5 i o (p5 i o))
    (l : Nat) (hl : l ≤ 5) (i o : Bool) : agrees u b e l i o (sh6 p0 p1 p2 p3 p4 p5 l i o) := by
  cases l; exact h0 i o; rename_i l; cases l; exact h1 i o; rename_i l
  cases l; exact h2 i o; rename_i l; cases l; exact h3 i o; rename_i l
  cases l; exact h4 i o; rename_i l; cases l; exact h5 i o; omega
theorem sh7_ok {u b e : Nat} {p0 p1 p2 p3 p4 p5 p6 : Pkt}
    (h0 : ∀ i o, agrees u b e 0 i o (p0 i o)) (h1 : ∀ i o, agrees u b e 1 i o (p1 i o))
    (h2 : ∀ i o, agrees u b e 2 i o (p2 i o)) (h3 : ∀ i o, agrees u b e 3 i o (p3 i o))
    (h4 : ∀ i o, agrees u b e 4 i o (p4 i o)) (h5 : ∀ i o, agrees u b e 5 i o (p5 i o))
    (h6 : ∀ i o, agrees u b e 6 i o (p6 i o))
    (l : Nat) (hl : l ≤ 6) (i o : Bool) : agrees u b e l i o (sh7 p0 p1 p2 p3 p4 p5 p6 l i o) := by
  cases l; exact h0 i o; rename_i l; cases l; exact h1 i o; rename_i l
  cases l; exact h2 i o; rename_i l; cases l; exact h3 i o; rename_i l
  cases l; exact h4 i o; rename_i l; cases l; exact h5 i o; rename_i l; cases l; exact h6 i o; omega
def blk7 (s0 s1 s2 s3 s4 s5 s6 : Nat → Pkt) : Nat → Nat → Pkt
  | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | 5 => s5 | 6 => s6 | _ => fun _ _ _ _ => 0
theorem blk7_ok {u b : Nat} {s0 s1 s2 s3 s4 s5 s6 : Nat → Pkt}
    (h0 : ∀ l, l ≤ 6 → ∀ i o, agrees u b 0 l i o (s0 l i o))
    (h1 : ∀ l, l ≤ 5 → ∀ i o, agrees u b 1 l i o (s1 l i o))
    (h2 : ∀ l, l ≤ 4 → ∀ i o, agrees u b 2 l i o (s2 l i o))
    (h3 : ∀ l, l ≤ 3 → ∀ i o, agrees u b 3 l i o (s3 l i o))
    (h4 : ∀ l, l ≤ 2 → ∀ i o, agrees u b 4 l i o (s4 l i o))
    (h5 : ∀ l, l ≤ 1 → ∀ i o, agrees u b 5 l i o (s5 l i o))
    (h6 : ∀ l, l ≤ 0 → ∀ i o, agrees u b 6 l i o (s6 l i o))
    (e l : Nat) (h : e + l ≤ 6) (i o : Bool) :
    agrees u b e l i o (blk7 s0 s1 s2 s3 s4 s5 s6 e l i o) := by
  cases e; exact h0 l (by omega) i o; rename_i e
  cases e; exact h1 l (by omega) i o; rename_i e
  cases e; exact h2 l (by omega) i o; rename_i e
  cases e; exact h3 l (by omega) i o; rename_i e
  cases e; exact h4 l (by omega) i o; rename_i e
  cases e; exact h5 l (by omega) i o; rename_i e
  cases e; exact h6 l (by omega) i o; omega
end Alias29.PairLite
