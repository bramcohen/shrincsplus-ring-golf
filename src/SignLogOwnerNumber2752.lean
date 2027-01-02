import SignLogOwnerCell2752
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
section
open Alias29.Shortage (Ans)
open Uniform2754.Shortage (profile)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def Atom.start : Atom → ℕ
  | .ring r i _ _ _ _ => if r.val = 1 then i.val else 2*i.val
  | .tip o _ _ => 4*o.val
  | .merge h j _ _ => j.val * 2^(h.val+3)

def Atom.rank : Atom → ℕ
  | .ring r _ d _ _ _ => if r.val = 1 then 7-d.val else 15-d.val
  | .tip .. => 16
  | .merge h _ _ _ => 17+h.val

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

abbrev Seven (P : Type) :=
  ((((((P ⊕ Endpoint) ⊕ Endpoint) ⊕ Endpoint) ⊕ Endpoint) ⊕ Endpoint) ⊕ Endpoint) ⊕ Endpoint

abbrev PairSite (P V : Type) := (P ⊕ P) ⊕ (V × V)

def unarySite (row : Fin 2) (site : Fin 256) (d : Fin 8) : Endpoint ↪ Atom :=
  ⟨fun x => .ring row site d 0 x 0,by intro x y h; cases h; rfl⟩

def Named.finish (row : Fin 2) (site : Fin 256)
    (base : (if row.val = 1 then site.val else 2*site.val) = i)
    (rank : (if row.val = 1 then 0 else 8) = r)
    (a : Named A i n r) (pos : 0 < n) : Named (Seven A) i n (r+7) :=
  let next {P : Type} (j : ℕ) (lt : j < 7) (x : Named P i n (r+j)) :=
    x.addSite pos (unarySite row site ⟨6-j,by omega⟩) (fun _ => base)
      (by
        intro y
        change (if row.val = 1 then 7-(6-j) else 15-(6-j)) = r+j+1
        split <;> split at rank <;> omega)
  next 6 (by decide) (next 5 (by decide) (next 4 (by decide) (next 3 (by decide)
    (next 2 (by decide) (next 1 (by decide) (next 0 (by decide) a))))))
end
section
open Alias29.Shortage (Ans)
open Uniform2754.Shortage (profile)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

abbrev Inputs := Fin 256 → Endpoint × Endpoint
abbrev QuarterPorts := Seven (Fin 5)
abbrev HalfPorts := Seven (PairSite QuarterPorts Endpoint)
abbrev TipPorts := PairSite HalfPorts Endpoint

def quarterAt (load : Inputs) (j : Fin 256) : Named QuarterPorts j.val 1 7 :=
  let first : Named (Fin 5) j.val 1 0 :=
    { run := ⟨fun k => .ring 1 j 7 k (load j).1 (load j).2,by intro x y e; cases e; rfl⟩
      span := fun _ => ⟨Nat.le_refl _,Nat.lt_succ_self _⟩
      bound := fun _ => Nat.le_refl _ }
  Named.finish 1 j rfl rfl first (by decide)

def halfAt (load : Inputs) (j : ℕ) (lt : j < 128) : Named HalfPorts (2*j) 2 15 :=
  let site : Fin 256 := ⟨j,by omega⟩
  let left := quarterAt load ⟨2*j,by omega⟩
  let right := quarterAt load ⟨2*j+1,by omega⟩
  let pair : (Endpoint × Endpoint) ↪ Atom :=
    ⟨fun a => .ring 0 site 7 0 a.1 a.2,by rintro ⟨x,y⟩ ⟨z,w⟩ e; cases e; rfl⟩
  let head := (left.glue right).addSite (by decide) pair (fun _ => rfl) (fun _ => rfl)
  Named.finish 0 site rfl rfl head (by decide)

def tipAt (load : Inputs) (j : ℕ) (lt : j < 64) : Named TipPorts (4*j) 4 16 :=
  let owner : Fin 64 := ⟨j,lt⟩
  let left : Named HalfPorts (4*j) 2 15 := by
    rw [show 4*j = 2*(2*j) by omega]
    exact halfAt load _ (by omega)
  let right : Named HalfPorts (4*j+2) 2 15 := by
    rw [show 4*j+2 = 2*(2*j+1) by omega]
    exact halfAt load _ (by omega)
  let pair : (Endpoint × Endpoint) ↪ Atom :=
    ⟨fun a => .tip owner a.1 a.2,by rintro ⟨x,y⟩ ⟨z,w⟩ e; cases e; rfl⟩
  (left.glue right).addSite (by decide) pair (fun _ => rfl) (fun _ => rfl)

def Subtree : ℕ → Type
  | 0 => TipPorts
  | k+1 => PairSite (Subtree k) Label

def siteBlock (k j : ℕ) := j * 2^(k+2)

theorem block_left (k j : ℕ) : siteBlock k (2*j) = siteBlock (k+1) j := by
  unfold siteBlock
  rw [Nat.mul_comm 2 j,Nat.mul_assoc,show k+1+2 = k+2+1 by omega,
    Nat.pow_succ 2 (k+2),Nat.mul_comm 2 (2^(k+2))]

theorem block_right (k j : ℕ) : siteBlock k (2*j+1) = siteBlock (k+1) j + 2^(k+2) := by
  rw [← block_left,siteBlock,siteBlock,Nat.add_mul,Nat.one_mul]

theorem block_sum (k : ℕ) : 2^(k+2) + 2^(k+2) = (2:ℕ)^(k+1+2) := by
  rw [show k+1+2 = k+2+1 by omega,Nat.pow_succ 2 (k+2),Nat.mul_two]

def subtreeAt (load : Inputs) : ∀ k j : ℕ, k ≤ 5 → siteBlock k (j+1) ≤ 256 →
    Named (Subtree k) (siteBlock k j) (2^(k+2)) (16+k)
  | 0,j,_,hi => by
    change (j+1)*4 ≤ 256 at hi
    rw [siteBlock,Nat.mul_comm j]
    exact tipAt load j (by omega)
  | k+1,j,lim,hi => by
    have lt : j < 32 := by
      have m : 8 ≤ (2:ℕ)^(k+1+2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k+1+2)
      have h := Nat.mul_le_mul_left (j+1) m
      unfold siteBlock at hi
      omega
    have lhi : siteBlock k (2*j+1) ≤ 256 := by
      rw [block_right]
      unfold siteBlock at hi ⊢
      rw [Nat.add_mul,Nat.one_mul,← block_sum] at hi
      rw [← block_sum]
      have positive := Nat.two_pow_pos (k+2)
      omega
    have rhi : siteBlock k (2*j+1+1) ≤ 256 := by
      rw [show 2*j+1+1 = 2*(j+1) by omega,block_left]
      exact hi
    have left := subtreeAt load k (2*j) (by omega) lhi
    have right := subtreeAt load k (2*j+1) (by omega) rhi
    rw [block_left] at left
    rw [block_right] at right
    let call : (Label × Label) ↪ Atom :=
      ⟨fun a => .merge ⟨k,by omega⟩ ⟨j,lt⟩ a.1 a.2,
        by rintro ⟨x,y⟩ ⟨z,w⟩ e; cases e; rfl⟩
    have base : ∀ a, (call a).start = siteBlock (k+1) j := by
      intro a
      change j*2^(k+3) = j*2^(k+1+2)
      rfl
    have rank : ∀ a, (call a).rank = 16+k+1 := by
      intro a
      change 17+k = 16+k+1
      omega
    have result := (left.glue right).addSite (by have := Nat.two_pow_pos (k+2); omega) call base rank
    rw [block_sum] at result
    exact result

def numberAt (load : Inputs) (k : ℕ) (lim : k ≤ 5) (hi : siteBlock k 2 ≤ 256) :
    (Subtree k ⊕ Subtree k) ↪ Atom := by
  have left := subtreeAt load k 0 lim (by unfold siteBlock at hi ⊢; omega)
  have right := subtreeAt load k 1 lim hi
  have start : siteBlock k 1 = siteBlock k 0 + 2^(k+2) := by simp [siteBlock]
  rw [start] at right
  exact (left.glue right).run

def number {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) (load : Inputs) : Ports u ↪ Atom := by
  by_cases a : u = 16
  · subst u
    exact numberAt load 3 (by decide) (by decide)
  by_cases b : u = 32
  · subst u
    exact numberAt load 4 (by decide) (by decide)
  have c : u = 64 := (hu.resolve_left a).resolve_left b
  subst u
  exact numberAt load 5 (by decide) (by decide)
end
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
