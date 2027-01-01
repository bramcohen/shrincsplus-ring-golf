import SignLogUpperCell2752

/-! Disjoint positions in an expanded tree of 1024 units. -/
namespace Uniform2752.GiveUp.LogRows.Orders.UpperModel
open Alias29.Shortage (Ans)
open Uniform2752.JoinTails (Fixed Site widths moduli)
open Uniform2752.CountScreen (data)
open Uniform2752.CapRowBounds (rowMod label120)
open ShrincsGolfCandidate.Match (cntS)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
open OwnerModel (labelDec label_mod label_low lhs rhs separate includeBoth)

def startLeaf (j : Fin 1024) : ℕ := if j.val < 960 then j.val else 2*j.val - 960

def block (h j : ℕ) := j * 2^h

def Atom.start : Atom → ℕ
  | .first j _ => startLeaf j
  | .again j _ _ => startLeaf j
  | .merge h j _ _ => block (h.val+1) j.val

def Atom.rank : Atom → ℕ
  | .first .. => 0
  | .again .. => 0
  | .merge h _ _ _ => h.val+1

structure Named (P : Type) (i n rank : ℕ) where
  run : P ↪ Atom
  span : ∀ x, i ≤ (run x).start ∧ (run x).start < i+n
  bound : ∀ x, (run x).rank ≤ rank

variable {A B : Type} {i n r : ℕ}

def either (a : A ↪ Atom) (b : B ↪ Atom) (disj : ∀ x y, a x ≠ b y) : (A ⊕ B) ↪ Atom where
  toFun := Sum.elim a b
  inj' := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (a.injective h)
    · exact (disj x y h).elim
    · exact (disj y x h.symm).elim
    · exact congrArg Sum.inr (b.injective h)

def Named.glue (a : Named A i n r) (b : Named B (i+n) n r) :
    Named (A ⊕ B) i (n+n) r where
  run := either a.run b.run (fun x y e => by
    have l := (a.span x).2
    have k := (b.span y).1
    rw [e] at l
    omega)
  span := by
    rintro (x|y)
    · change i ≤ (a.run x).start ∧ (a.run x).start < _
      have := a.span x
      omega
    · change i ≤ (b.run y).start ∧ (b.run y).start < _
      have := b.span y
      omega
  bound := by
    rintro (x|y)
    · exact a.bound x
    · exact b.bound y

def Named.addSite (a : Named A i n r) (pos : 0 < n) (b : B ↪ Atom)
    (base : ∀ y, (b y).start = i) (rank : ∀ y, (b y).rank = r+1) :
    Named (A ⊕ B) i n (r+1) where
  run := either a.run b (fun x y e => by
    have h := a.bound x
    rw [e,rank] at h
    omega)
  span := by
    rintro (x|y)
    · exact a.span x
    · change i ≤ (b y).start ∧ (b y).start < _
      rw [base]
      omega
  bound := by
    rintro (x|y)
    · exact Nat.le_succ_of_le (a.bound x)
    · exact Nat.le_of_eq (rank y)

abbrev AtPos (P : Type) (h j : ℕ) := Named P (block h j) (2^h) h

theorem block_left (h j : ℕ) : block h (2*j) = block (h+1) j := by
  unfold block
  rw [Nat.mul_comm 2 j, Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm 2 (2^h)]

theorem block_right (h j : ℕ) : block h (2*j+1) = block (h+1) j + 2^h := by
  rw [← block_left,block,block,Nat.add_mul,Nat.one_mul]

theorem block_succ (h j : ℕ) : block h (j+1) = block h j + 2^h := by
  rw [block,block,Nat.add_mul,Nat.one_mul]

abbrev Branch (X Y : Type) := (X ⊕ Y) ⊕ (Label × Label)

/-- Reindex the interval without transporting the port embedding. -/
def Named.reindex {i' n' : ℕ} (a : Named A i n r) (base : i = i') (len : n = n') :
    Named A i' n' r where
  run := a.run
  bound := a.bound
  span := by rw [← base,← len]; exact a.span

theorem Named.reindex_run {i' n' : ℕ} (a : Named A i n r) (base : i = i') (len : n = n') :
    (a.reindex base len).run = a.run := rfl

def combine (h j : ℕ) (hh : h < 10) (hj : j < 1024)
    (L : AtPos A h (2*j)) (R : AtPos B h (2*j+1)) : AtPos (Branch A B) (h+1) j := by
  let left := L.reindex (block_left h j) rfl
  let right := R.reindex (block_right h j) rfl
  let call : (Label × Label) ↪ Atom :=
    ⟨fun p => .merge ⟨h,hh⟩ ⟨j,hj⟩ p.1 p.2,by rintro ⟨a,b⟩ ⟨c,d⟩ e; cases e; rfl⟩
  let pair := (left.glue right).addSite (by have := Nat.two_pow_pos h; omega) call
    (fun _ => rfl) (fun _ => rfl)
  exact pair.reindex rfl (show 2^h + 2^h = (2:ℕ)^(h+1) by rw [Nat.pow_succ,Nat.mul_two])

def grow (P : Type) : ℕ → Type
  | 0 => P
  | d+1 => Branch (grow P d) (grow P d)

def growAt {P : Type} {b lo hi : ℕ} (cap : hi ≤ 1024)
    (leaf : ∀ j, lo ≤ block b j → block b (j+1) ≤ hi → AtPos P b j) :
    ∀ d j : ℕ, b+d ≤ 10 → lo ≤ block (b+d) j → block (b+d) (j+1) ≤ hi →
      AtPos (grow P d) (b+d) j
  | 0,j,_,l,r => leaf j l r
  | d+1,j,depth,l,r => by
    have hj : j < 1024 := by
      have p := Nat.two_pow_pos (b+(d+1))
      have v := Nat.mul_le_mul_left (j+1) p
      unfold block at r
      omega
    rw [← Nat.add_assoc] at l r
    have mid : block (b+d) (2*j+1) ≤ hi := by
      rw [block_right]
      rw [block_succ, Nat.pow_succ 2 (b+d)] at r
      omega
    have endR : block (b+d) (2*j+1+1) ≤ hi := by
      rw [show 2*j+1+1 = 2*(j+1) by omega,block_left]
      exact r
    exact combine (b+d) j (by omega) hj
      (growAt cap leaf d (2*j) (by omega) (by rw [block_left]; exact l) mid)
      (growAt cap leaf d (2*j+1) (by omega) (by rw [block_right]; exact Nat.le_trans l (Nat.le_add_right _ _)) endR)

#print axioms Named.reindex_run
#print axioms block_left
#print axioms block_right
#print axioms block_succ
end Uniform2752.GiveUp.LogRows.Orders.UpperModel
