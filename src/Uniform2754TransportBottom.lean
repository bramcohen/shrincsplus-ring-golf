import Uniform2754TransportConditioned
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom
open Uniform2754.Calls
noncomputable section
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 550

abbrev Row := {j : ℕ // 2 ≤ j ∧ j ≤ 45}
abbrev Site := Fin 2049
abbrev Degree := Fin 36
abbrev Seed := Fin (2^128)

def serial (j : Row) (i : Site) (d : Degree) :=
  (d.val+1) * 2^8 + i.val * 2^14 + j.val * 2^26

def packet (p : Position) (j : Row) (i : Site) (d : Degree) (x y : Wire.Label) : Cell :=
  ⟨231 + p.val * 2^8 + serial j i d * 2^64 + y.val * 2^254 + x.val * 2^383, by
    have hr := j.property
    unfold serial
    omega⟩

theorem row_field (p j i d x y) : ((packet p j i d x y).val / 2^90) % 64 = j.val := by
  have hr := j.property
  simp only [packet,serial]
  omega

theorem earlier (p j i d x y) : Earlier (packet p j i d x y) := by
  apply earlier_row
  rw [row_field]
  exact j.property.1

theorem test_layout (p j i d x y) :
    (packet p j i d x y).val =
      231 + p.val * 2^8 + (1 + (4096*j.val+i.val)*64 + d.val)*2^72 +
        y.val*2^254 + x.val*2^383 := by
  simp only [packet,serial]
  omega

def draw (T : Table) (p : Position) (j : Row) (i : Site) (d : Degree)
    (x y : Wire.Label) := T (packet p j i d x y)

def privateSeed (sk : Answer) : Seed := ⟨sk.val / 2^128,by omega⟩
def row45 : Row := ⟨45,by decide⟩
def seedWord (v : Seed) : Wire.Label := ⟨v.val,by omega⟩
def firstWord (v : Answer) : Wire.Label := ⟨v.val % 2^128,by omega⟩
def guardWord (v : Answer) : Wire.Label :=
  ⟨v.val % 2^121 + (v.val / 2^128 % 2^64 % 135) * 2^121, by omega⟩

abbrev Draw := Position → Row → Site → Degree → Wire.Label → Wire.Label → Answer

/-- Starting with the answer above degree d, apply unary calls d,...,0.
The tail is recursive on the remaining number of calls. -/
def down (T : Draw) (p : Position) (j : Row) (i : Site) :
    (d : ℕ) → d < 36 → Wire.Label → Menu.Label
  | 0, _, x => label (T p j i 0 x 0)
  | d+1, h, x => down T p j i d (by omega)
      (encode (label (T p j i ⟨d+1,h⟩ x 0)))

def terminal (T : Draw) (seed : Seed) (p : Position) (i : Site) :=
  let a := firstWord (T p row45 i 35 (seedWord seed) 0)
  let b := guardWord (T p row45 i 34 a 0)
  down T p row45 i 33 (by decide) b

/-- Row 45 has 36 calls. Earlier rows make one pair call at cap, then cap unary calls. -/
def cap (j : Row) : Degree :=
  if j.val < 4 then 7 else if j.val < 8 then 6 else if j.val < 32 then 8
  else if j.val < 44 then 7 else if j.val = 44 then 11 else 35

def join (T : Draw) (p : Position) (j : Row) (i : Site) (x y : Menu.Label) :=
  let z := T p j i (cap j) (encode x) (encode y)
  down T p j i ((cap j).val-1) (by have := (cap j).isLt; omega) (encode (label z))

def child (i : Site) (b : Bool) : Site := ⟨(2*i.val+b.toNat)%2049,Nat.mod_lt _ (by decide)⟩

/-- Bottom-up layer zero is the terminal row. At layer 43 the output is row two. -/
def layer (T : Draw) (seed : Seed) (p : Position) : (n : ℕ) → n ≤ 43 → Site → Menu.Label
  | 0, _, i => terminal T seed p i
  | n+1, h, i =>
    let prev := layer T seed p n (by omega)
    join T p ⟨44-n,by omega⟩ i (prev (child i false)) (prev (child i true))

def fromDraw (sk : Answer) (T : Draw) : Base := fun p i b =>
  layer T (privateSeed sk) p 43 (by decide) (child ⟨i.val,by omega⟩ b)

def base (sk : Answer) (T : Table) : Base := fromDraw sk (draw T)

theorem row_two (i : Fin 256) (b : Bool) :
    (child ⟨i.val,by omega⟩ b).val = 2*i.val+b.toNat := by
  apply Nat.mod_eq_of_lt
  cases b <;> simp <;> omega

theorem separate (p j i d x y) : ¬LocalKey (packet p j i d x y) := by
  rintro (⟨r,he⟩|⟨r,he⟩)
  · have hr := row_field p j i d x y
    rw [←he] at hr
    have hh := j.property
    simp only [Wire.Ring.packet,Wire.Ring.serial] at hr
    omega
  · simp only [Wire.Root.packet,packet] at he
    omega

theorem base_eq (sk : Answer) (T U : Table) (same : ∀ k, ¬LocalKey k → T k = U k) :
    base sk T = base sk U := by
  have e : draw T = draw U := by
    funext p j i d x y
    exact same (packet p j i d x y) (separate p j i d x y)
  exact congrArg (fromDraw sk) e

theorem external (sk : Answer) : External (base sk) := by
  intro A B agree
  apply base_eq
  intro k hk
  apply agree k
  intro b i e
  exact hk (.inl ⟨Wire.quarter i.1 i.2.1 i.2.2 (encode (b i.1 i.2.1 false))
    (encode (b i.1 i.2.1 true)),congrArg Fin.val e⟩)

#print axioms external
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom
