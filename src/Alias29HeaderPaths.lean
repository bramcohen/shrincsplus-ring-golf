import Alias29HeaderUniform
import Alias29Population
namespace Alias29.Header.Price
open Finset Short2755.Primary.RootGame.Alias29
noncomputable section
set_option maxHeartbeats 800000
variable {q u : ℕ} (p : Tapes (Fin q))

def visits (j : ℕ) := univ.image fun i => (p.pos i (j+1)).val
def sends (j : ℕ) := univ.image fun i => (Short2755.Primary.RootGame.Alias29.step
  (p.pos i j) (!(p.dir i j))).val

def joins : ℕ → ℕ → ℕ → Prop
  | 0,j,x => x ∈ visits p j
  | n+1,j,x => ∀ b : ℕ, b < 2 → joins n (j+1) ((2*x+b)%2049) ∨
      (2*x+b)%2049 ∈ sends p (j+1)

open Classical
def built (j : ℕ) := (range 2049).filter fun x => joins p (45-j) j x

theorem bitlt (b : Bool) : b.toNat < 2 := by cases b <;> decide

def physical (z : ℕ) (h : joins p 45 0 z) (hz : z < 2049) (hf : z ∉ visits p 0) : Stream q where
  z := z
  V := visits p
  S := sends p
  K := built p
  root := by rw [Nat.mod_eq_of_lt hz];exact mem_filter.mpr ⟨mem_range.mpr hz,h⟩
  free := by rw [Nat.mod_eq_of_lt hz];exact hf
  next := by
    intro j hj x hx b hb
    have r := (mem_filter.mp hx).2
    rw [show 45-j=45-(j+1)+1 by omega,joins] at r
    rcases r b hb with m|m
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),m⟩)
    · exact mem_union_right _ m
  parent := by
    intro j _ y hy
    rcases mem_union.mp hy with m|m
    · obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact ⟨_,mem_image.mpr ⟨i,mem_univ _,rfl⟩,_,bitlt (p.dir i (j+1)),
        (congrArg Fin.val (p.follows i (j+1))).symm⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact ⟨_,mem_image.mpr ⟨i,mem_univ _,rfl⟩,_,bitlt (!(p.dir i (j+1))),rfl⟩
  reduced := by
    intro j x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (p.pos i (j+1)).isLt
  send := fun j => card_image_le.trans (by simp)
  final := by
    apply le_trans (b:=(visits p 45).card) _ (card_image_le.trans (by simp))
    exact card_le_card fun _ hx => (mem_filter.mp hx).2

def reads (v : Fin q → Fin (volume u)) :=
  (∀ i, (p.pos i 0).val = (v i).val / 2^17) ∧
  ∀ i j, j ≤ 16 → (p.dir i j).toNat = (v i).val / 2^(16-j) % 2

variable {p} {v : Fin q → Fin (volume u)}

theorem readSite (r : reads p v) (i : Fin q) (j : ℕ) (hj : j ≤ 17) :
    (p.pos i j).val = (v i).val/2^(17-j)%2049 := by
  induction j with
  | zero =>
    have h := (p.pos i 0).isLt
    rw [r.1] at h
    exact (r.1 i).trans (Nat.mod_eq_of_lt h).symm
  | succ j ih =>
    rw [p.follows]
    simp only [Short2755.Primary.RootGame.Alias29.step,ih (by omega),r.2 i j (by omega)]
    rw [show 17-(j+1)=16-j by omega,show 17-j=16-j+1 by omega,
      Nat.pow_succ,← Nat.div_div_eq_div_mul]
    omega

theorem readSibling (r : reads p v) (i : Fin q) (j : ℕ) (hj : j ≤ 16) :
    (Short2755.Primary.RootGame.Alias29.step (p.pos i j) (!(p.dir i j))).val =
      flip ((v i).val/2^(16-j))%2049 := by
  have inv : ∀ b : Bool, (!b).toNat = 1-b.toNat := by intro b;cases b <;> decide
  simp only [Short2755.Primary.RootGame.Alias29.step,readSite r i j (by omega),inv,r.2 i j hj,flip]
  rw [show 17-j=16-j+1 by omega,Nat.pow_succ,← Nat.div_div_eq_div_mul]
  omega

theorem widthBound (r : reads p v) (i : Fin q) (j : ℕ) :
    (p.pos i (j+1)).val < 2^j*(2*u) := by
  have h : (v i).val < u*2^17 := (v i).isLt
  induction j with
  | zero =>
    rw [readSite r i _ (by decide)]
    norm_num
    omega
  | succ j ih =>
    rw [p.follows,Nat.pow_succ,mul_assoc,show 2*(2*u)=(2*u)*2 by omega,← mul_assoc]
    simp only [Short2755.Primary.RootGame.Alias29.step]
    have := bitlt (p.dir i (j+1))
    omega

def possible (o : Fin u) (a : Bool) (w : Fin q → Fin (volume u)) :=
  ∃ t : Tapes (Fin q), reads t w ∧ (∀ i, (t.pos i 0).val ≠ o.val) ∧ joins t 45 0 (2*o.val+a.toNat)

theorem realize (hu : u ≤ 64) (o : Fin u) (a : Bool) (h : possible o a v) :
    ∃ s : Stream q, Rooted s u ∧ s.z = 2*o.val+a.toNat ∧ aligned s (uniform o) s v := by
  obtain ⟨p,r,avoid,hp⟩ := h
  have ha := bitlt a
  have hf : 2*o.val+a.toNat ∉ visits p 0 := by
    intro hv
    obtain ⟨i,_,e⟩ := mem_image.mp hv
    apply avoid i
    change (p.pos i 1).val = _ at e
    rw [r.1];rw [readSite r i 1 (by decide)] at e
    have h : (v i).val < u*2^17 := (v i).isLt
    norm_num at e
    omega
  let s := physical p _ hp (by omega) hf
  let t : Tracks s := {
    p := fun i j => p.pos i (j+1)
    d := fun i j => p.dir i (j+1)
    follow := fun i j => p.follows i (j+1)
    cover := by
      intro j x hx
      obtain ⟨i,_,e⟩ := mem_image.mp hx
      exact ⟨i,e⟩ }
  let e : Emissions s := {
    u := fun i j => (Short2755.Primary.RootGame.Alias29.step (p.pos i j) (!(p.dir i j))).val
    cover := by
      intro j x hx
      obtain ⟨i,_,eq⟩ := mem_image.mp hx
      exact ⟨i,eq⟩ }
  refine ⟨s,⟨show 2*o.val+a.toNat < 2*u by omega,?_⟩,rfl,rfl,rfl,rfl,?_,t,e,?_,readSibling r⟩
  · intro j x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact widthBound r i j
  · intro i
    exact mem_filter.mpr ⟨mem_univ _,(r.1 i) ▸ avoid i⟩
  · intro i j hj
    have w := readSite r i (j+1) (by omega)
    rw [show 17-(j+1)=16-j by omega] at w
    exact w
#print axioms realize
end
end Alias29.Header.Price
