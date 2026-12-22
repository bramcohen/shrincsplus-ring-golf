import Uniform2754ChainFootprintShape
import Uniform2754ChainFootprintCeiling

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Port
open Sparse.Roll
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000000
set_option Elab.async false

abbrev Coefficients := ℕ → ℕ → ℕ
abbrev Cache := ℕ → Bool → Bool → Option Coefficients

def Hits (A : Deck) (N d : ℕ) (i o : Bool) (g : Coefficients) :=
  ∀ k s, k+d ≤ N → s ≤ k+d → g k s = Blend.combine A N k d i o s

def Valid (A : Deck) (N : ℕ) (B : Cache) :=
  ∀ d i o g, B d i o = some g → Hits A N d i o g

def empty : Cache := fun _ _ _ => none

def save (B : Cache) (d : ℕ) (i o : Bool) (g : Coefficients) : Cache :=
  fun a u v => if a=d ∧ u=i ∧ v=o then some g else B a u v

theorem blank (A : Deck) (N : ℕ) : Valid A N empty := by
  intro d i o g h
  cases h

theorem Valid.save {A : Deck} {N d : ℕ} {i o : Bool} {g : Coefficients}
    {B : Cache} (v : Valid A N B) (ok : Hits A N d i o g) : Valid A N (save B d i o g) := by
  intro a u w h hit
  rw [Port.save] at hit
  split at hit
  · rename_i test
    rcases test with ⟨rfl,rfl,rfl⟩
    cases hit
    exact ok
  · exact v _ _ _ _ hit

def fields (N width code : ℕ) : Coefficients :=
  fun k s => Index.digit width code (k*(N+1)+s)

def grid (N R Z : ℕ) : Coefficients := fun k s => Gather.read N k s R Z

theorem hits_of_check {A : Deck} {N d : ℕ} {i o : Bool} {g : Coefficients}
    (h : ∀ k : Fin (N-d+1), ∀ s : Fin (k.val+d+1),
      g k.val s.val = Blend.combine A N k.val d i o s.val) :
    Hits A N d i o g := by
  intro k s hk hs
  exact h ⟨k,by omega⟩ ⟨s,Nat.lt_succ_of_le hs⟩

theorem Hits.change {A : Deck} {N d : ℕ} {i o : Bool} {g h : Coefficients}
    (v : Hits A N d i o g)
    (f : ∀ k : Fin (N-d+1), ∀ s : Fin (k.val+d+1), g k.val s.val = h k.val s.val) :
    Hits A N d i o h := by
  intro k s hk hs
  have same : g k s = h k s := f ⟨k,by omega⟩ ⟨s,Nat.lt_succ_of_le hs⟩
  exact same.symm.trans (v k s hk hs)

def value (A : Deck) (B : Cache) (N k d : ℕ) (i o : Bool) (s : ℕ) :=
  if k+d ≤ N then
    match B d i o with
    | some g => g k s
    | none => Blend.combine A N k d i o s
  else Blend.combine A N k d i o s

theorem value_eq {A : Deck} {B : Cache} {N : ℕ} (v : Valid A N B) (k d : ℕ)
    (i o : Bool) (s : ℕ) (hs : s ≤ k+d) :
    value A B N k d i o s = Blend.combine A N k d i o s := by
  rw [value]
  split
  · rename_i hk
    split
    · rename_i g hit
      exact v d i o g hit k s hk hs
    · rfl
  · rfl

def slice (A : Deck) (B : Cache) (N k d : ℕ) (i : Bool) (S : Bool → ℕ → Cell) :=
  Lanes.dot S (Lanes.pairs (value A B N k d i) (k+d+1))

theorem slice_eq {A : Deck} {B : Cache} {N : ℕ} (v : Valid A N B)
    (k d : ℕ) (i : Bool) (S : Bool → ℕ → Cell) :
    slice A B N k d i S = Lanes.slice A N k d i S := by
  simp only [slice,Lanes.slice,Lanes.pairs_ok]
  apply Blend.series_congr
  intro j hj
  rw [value_eq v k d i _ _ (by omega)]

def diagonal (A : Deck) (B : Cache) (N n k d : ℕ) (i : Bool) (P : PartialPage) (r : ℕ) :=
  let fallback := fun _ : Unit => slice A B N k d i (Lanes.basic n r (k+d) P)
  match slice A B N k d i (Lanes.pack n P) with
  | none => fallback ()
  | some z =>
    if z < (1 <<< (Lanes.width n*(n+2))) then
      some (Index.digit (Lanes.width n) z (min n (r+(k+d))))
    else fallback ()

def pool (u b n N : ℕ) (A : Deck) (B : Cache) (P : PartialPage) (k r : ℕ) (i : Bool) (cut : ℕ) :=
  Sparse.Roll.put k fun k => Sparse.Roll.put r fun r => Sparse.Roll.put cut fun cut =>
  let L := Packed.pool u b n k r
  let start := min (n+1) cut
  Sparse.Roll.evalTerms (fun j => Blend.weight u b n k L (start+j))
    (fun j => Sparse.Roll.put (start+j) fun d => Sparse.Roll.flag i fun i =>
      diagonal A B N n k d i P r)
    (n-k+1-start)

def quick (u b n N : ℕ) (A : Deck) (B : Cache) (P : PartialPage) (w : Window) (i : Bool) (cut : ℕ) :=
  Sparse.Roll.put cut fun c =>
    if c = 0 then pool u b n N A B P w.k (w.x+w.y+w.z) i 0
    else if n-w.k < c then Shape.fine u b n N A P w i c
    else add (Shape.fine u b n N A P w i c) (pool u b n N A B P w.k (w.x+w.y+w.z) i c)

def shared (u b n N : ℕ) (A : Deck) (B : Cache) (C : Switches) (P : PartialPage) : PartialPage where
  kept i w := if w.k+w.x+w.y+w.z ≤ n then
    raiseValue (Packed.scale u b n 1) (quick u b n N A B P w i (C b i w))
    else none
  other i k r := if k+r ≤ n then
    raiseValue (Packed.scale u b n 1) (pool u b n N A B P k r i 0) else none

def stage (u n N v b : ℕ) (A : Deck) (B : Cache) (C : Switches) (P : PartialPage) :=
  Shape.normal (pad (shared u b n N A B C P) v)

def seven (u n N : ℕ) (A : ℕ → Deck) (B : ℕ → Cache) (C : Switches) (v : ℕ) (P : PartialPage) :=
  let p₇ := Sparse.Roll.remember P
  let p₆ := stage u n N v 6 (A 4) (B 4) C p₇
  let p₅ := stage u n N v 5 (A 4) (B 4) C p₆
  let p₄ := stage u n N v 4 (A 4) (B 4) C p₅
  let p₃ := stage u n N v 3 (A 4) (B 4) C p₄
  let p₂ := stage u n N v 2 (A 4) (B 4) C p₃
  let p₁ := stage u n N v 1 (A 1) (B 1) C p₂
  stage u n N v 0 (A 0) (B 0) C p₁

section
variable {A : Deck} {B : Cache} {N : ℕ} (v : Valid A N B)
include v

theorem diagonal_eq (n k d : ℕ) (i : Bool) (P : PartialPage) (r : ℕ) :
    diagonal A B N n k d i P r = Lanes.diagonal A N n k d i P r := by
  simp only [diagonal,Lanes.diagonal,slice_eq v] <;>
    cases Lanes.slice A N k d i (Lanes.pack n P) <;> rfl

theorem pool_eq (u b n : ℕ) (P : PartialPage) (k r : ℕ) (i : Bool) (cut : ℕ) :
    pool u b n N A B P k r i cut = Lanes.pool u b n N A P k r i cut := by
  simp only [pool,Lanes.pool,diagonal_eq v]

theorem quick_eq (u b n : ℕ) (P : PartialPage) (w : Window) (i : Bool) (cut : ℕ) :
    quick u b n N A B P w i cut = Shape.quick u b n N A P w i cut := by
  simp only [quick,Shape.quick,pool_eq v]

theorem shared_eq (u b n : ℕ) (C : Switches) (P : PartialPage) :
    shared u b n N A B C P = Shape.shared u b n N A C P := by
  simp only [shared,Shape.shared,quick_eq v,pool_eq v]

theorem stage_eq (u n r b : ℕ) (C : Switches) (P : PartialPage) :
    stage u n N r b A B C P = Shape.stage u n N r b A C P := by
  rw [stage,Shape.stage,shared_eq v]
end

theorem seven_eq (u n N : ℕ) (A : ℕ → Deck) (B : ℕ → Cache) (C : Switches)
    (v : ℕ) (P : PartialPage) (v₀ : Valid (A 0) N (B 0)) (v₁ : Valid (A 1) N (B 1))
    (v₄ : Valid (A 4) N (B 4)) (h₂ : A 2 = A 4) (h₃ : A 3 = A 4)
    (h₅ : A 5 = A 4) (h₆ : A 6 = A 4) :
    seven u n N A B C v P = Sparse.Roll.run u n N A C 7 v P 7 := by
  rw [← Shape.seven_eq u n N A C v P h₂ h₃ h₅ h₆]
  simp only [seven,Shape.seven,stage_eq v₀,stage_eq v₁,stage_eq v₄]

#print axioms seven_eq

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Port
