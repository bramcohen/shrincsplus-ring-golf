import Std

/-! The 512-bit private ring and owner-root packets in uniform2754_quarter.py.
Little-endian fields are written as sums of shifted unsigned integers.
No two populated fields overlap. -/
namespace Uniform2754.Calls.Wire
set_option maxHeartbeats 300000

abbrev Position := Fin (2^48)
abbrev Label := Fin (2^129)

structure Ring where
  p : Position
  row : Fin 2
  site : Fin 256
  degree : Fin 8
  nonce : Fin 5
  x : Label
  y : Label

def Ring.serial (r : Ring) : Nat :=
  (r.degree.val+1) * 2^8 + r.site.val * 2^14 + r.row.val * 2^26 + r.nonce.val * 2^32

def Ring.packet (r : Ring) : Nat :=
  231 + r.p.val * 2^8 + r.serial * 2^64 + r.y.val * 2^254 + r.x.val * 2^383

theorem Ring.bound (r : Ring) : r.packet < 2^512 := by
  unfold packet serial
  omega

private theorem digits {a b c d m : Nat} (ha : a < m) (hc : c < m)
    (e : a + b*m = c + d*m) : a = c ∧ b = d := by
  have h := congrArg (· % m) e
  simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc] at h
  subst c
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) (Nat.add_left_cancel e)⟩

theorem Ring.unique {r s : Ring} (eq : r.packet = s.packet) : r = s := by
  unfold packet serial at eq
  obtain ⟨e,x⟩ := digits (by omega) (by omega) eq
  obtain ⟨e,y⟩ := digits (by omega) (by omega) e
  obtain ⟨e,ser⟩ := digits (by omega) (by omega) e
  obtain ⟨_,pos⟩ := digits (by decide) (by decide) e
  obtain ⟨e,n⟩ := digits (by omega) (by omega) ser
  obtain ⟨e,j⟩ := digits (by omega) (by omega) e
  obtain ⟨e,i⟩ := digits (by omega) (by omega) e
  have d : r.degree.val = s.degree.val := by omega
  cases r; cases s
  congr 1
  · exact Fin.ext pos
  · exact Fin.ext j
  · exact Fin.ext i
  · exact Fin.ext d
  · exact Fin.ext n
  · exact Fin.ext x
  · exact Fin.ext y

structure Root where
  p : Position
  owner : Fin 64
  x : Label
  y : Label

def hi (x : Label) : Fin 2 := ⟨x.val / 2^128, by omega⟩
def lo (x : Label) : Fin (2^128) := ⟨x.val % 2^128, by omega⟩

private theorem parts {x y : Label} (h : (hi x).val = (hi y).val)
    (l : (lo x).val = (lo y).val) : x = y := by
  apply Fin.ext
  change x.val / 2^128 = y.val / 2^128 at h
  change x.val % 2^128 = y.val % 2^128 at l
  omega

def Root.packet (r : Root) : Nat :=
  5 * 2^8 + (hi r.x).val * 2^40 + (hi r.y).val * 2^41 +
    r.p.val * 2^64 + r.owner.val * 2^112 +
    (lo r.x).val * 2^128 + (lo r.y).val * 2^256

theorem Root.bound (r : Root) : r.packet < 2^512 := by
  unfold packet
  omega

theorem Root.unique {r s : Root} (eq : r.packet = s.packet) : r = s := by
  unfold packet at eq
  obtain ⟨e,ylo⟩ := digits (by omega) (by omega) eq
  obtain ⟨e,xlo⟩ := digits (by omega) (by omega) e
  obtain ⟨e,ow⟩ := digits (by omega) (by omega) e
  obtain ⟨e,pos⟩ := digits (by omega) (by omega) e
  obtain ⟨e,yhi⟩ := digits (by omega) (by omega) e
  obtain ⟨_,xhi⟩ := digits (by decide) (by decide) e
  have xe : r.x = s.x := parts xhi xlo
  have ye : r.y = s.y := parts yhi ylo
  cases r; cases s
  congr 1
  · exact Fin.ext pos
  · exact Fin.ext ow

theorem separate (r : Ring) (s : Root) : r.packet ≠ s.packet := by
  unfold Ring.packet Root.packet
  omega

/-- The quarter nonce appears only on the degree-seven pair. The two
ordered inputs of a half or owner root remain in their original order. -/
def quarter (p : Position) (i : Fin 256) (n : Fin 5) (x y : Label) : Ring :=
  ⟨p,1,i,7,n,x,y⟩

def half (p : Position) (i : Fin 128) (x y : Label) : Ring :=
  ⟨p,0,⟨i.val,by omega⟩,7,0,x,y⟩

def unary (p : Position) (j : Fin 2) (i : Fin 256) (e : Fin 7) (x : Label) : Ring :=
  ⟨p,j,i,⟨e.val,by omega⟩,0,x,0⟩

theorem quarter_nonce {p i x y n m} (h : (quarter p i n x y).packet =
    (quarter p i m x y).packet) : n = m := congrArg Ring.nonce (Ring.unique h)

theorem unary_input {p j i e x y} (h : (unary p j i e x).packet =
    (unary p j i e y).packet) : x = y := congrArg Ring.x (Ring.unique h)

#print axioms Ring.unique
#print axioms Root.unique
#print axioms separate
end Uniform2754.Calls.Wire
