import Uniform2752JoinHeap
import Uniform2752JoinPackets
import Uniform2752JoinReplay

/-! Concrete heap producer classes. The chain calculation can be any
function of the PRF and chain table. Doubled tips consult the kind-1
packet with the same nonce before producing the kind-9 packet. -/

namespace Uniform2752.JoinProducer
open Uniform2752.JoinPackets Uniform2752.JoinHeap Uniform2752.JoinReplay
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev X := BitVec 512
abbrev G := Table X

structure Tree where
  layer : Fin 4
  tree : PacketWord

namespace Tree
variable (T : Tree)

def doubled : Prop := T.layer = 1 ∨ T.layer = 2

def producer (k : ℕ) : Producer :=
  if hk : 1 ≤ k ∧ k < 2 * leaves T.layer then
    if hi : k < leaves T.layer then
      ⟨2,T.layer,⟨index k,(inner hk.1 hi).1⟩,
        ⟨level T.layer k,(inner hk.1 hi).2.1⟩,T.tree⟩
    else
      ⟨if T.doubled then 9 else 1,T.layer,
        ⟨leaf T.layer k,leaf_lt (by omega) hk.2⟩,0,T.tree⟩
  else ⟨0,T.layer,0,0,T.tree⟩

theorem inject {k m : ℕ} (valid : 1 ≤ m ∧ m < 2*leaves T.layer)
    (e : T.producer k = T.producer m) : k = m := by
  have kind := congrArg Producer.kind e
  have idx := congrArg (fun p => p.index.val) e
  have lvl := congrArg (fun p => p.level.val) e
  by_cases hk : 1 ≤ k ∧ k < 2*leaves T.layer
  · by_cases a : k < leaves T.layer <;> by_cases b : m < leaves T.layer <;>
      simp only [producer, dif_pos valid, dif_pos hk, a, b, dif_pos, dif_neg, not_false_eq_true]
        at kind idx lvl
    · exact inner_inj hk.1 a valid.1 b idx lvl
    · split at kind <;> contradiction
    · split at kind <;> contradiction
    · exact leaf_inj (by omega) hk.2 (by omega) valid.2 idx
  · simp only [producer, dif_neg hk, dif_pos valid] at kind
    split at kind
    · simp at kind
    · by_cases d : T.doubled <;> simp [d] at kind

abbrev Site := {j : ℕ // 1 ≤ j ∧ j < leaves T.layer}

def child (j : T.Site) (s : Bool) := if s then 2*j.val+1 else 2*j.val

theorem child_ok (j : T.Site) (s : Bool) :
    1 ≤ T.child j s ∧ T.child j s < 2 * leaves T.layer := by
  have := j.property
  unfold child
  split <;> omega

def siblingsAt (j : T.Site) : Bool ↪ Producer where
  toFun s := T.producer (T.child j s)
  inj' a b e := by
    have h := T.inject (T.child_ok j b) e
    cases a <;> cases b <;> simp [child] at h ⊢

def reserve (j : T.Site) := pool (T.siblingsAt j)

theorem below (j : T.Site) (k : ℕ) (hk : 4*j.val ≤ k) (b : Body) :
    packet (T.producer k) b ∉ Set.range (T.reserve j) := by
  apply outside (p := T.siblingsAt j)
  intro s e
  have same := T.inject (T.child_ok j s) e
  have := j.property
  unfold child at same
  split at same <;> omega

theorem kind_ok (j : T.Site) (s : Bool) :
    (T.siblingsAt j s).kind = 2 ∨
    (T.siblingsAt j s).kind = (if T.doubled then 9 else 1) := by
  change (T.producer (T.child j s)).kind = 2 ∨ _
  change _ ∨ (T.producer (T.child j s)).kind = _
  simp only [producer, dif_pos (T.child_ok j s)]
  split <;> simp

/-- Includes tag-1 coefficient packets and kind-0 chain packets. -/
abbrev Base := {x : X // ∀ p b, x = packet p b → p.kind = 0}
abbrev Prepare := (Base → BitVec 256) → ℕ → Fin 8 × (Fin 6 → PacketWord)

def tip (f : Prepare) (g : G) (k n : ℕ) : Body :=
  let z := f (fun x => g x.val) k
  let i : Fin 8 := ⟨n % 8,Nat.mod_lt _ (by decide)⟩
  let b := (i,z)
  if T.doubled then second i (g (packet { T.producer k with kind := 1 } b)) else b

theorem tip_eq (f : Prepare) (j : T.Site) (g h : G) (same : Same (T.reserve j) g h)
    (k n : ℕ) : T.tip f g k n = T.tip f h k n := by
  have base : (fun x : Base => g x.val) = fun x => h x.val := by
    funext x
    apply same
    rintro ⟨⟨s,b⟩,e⟩
    have z := x.property (T.siblingsAt j s) b e.symm
    rcases T.kind_ok j s with a | a
    · rw [a] at z; contradiction
    · rw [a] at z; split at z <;> contradiction
  unfold tip
  rw [base]
  dsimp only
  split
  · congr 1
    apply same
    apply outside (p := T.siblingsAt j)
    intro s e
    have z : (T.siblingsAt j s).kind = 1 := congrArg Producer.kind e.symm
    rcases T.kind_ok j s with a | a
    · rw [a] at z; contradiction
    · rw [a, if_pos (by assumption)] at z; contradiction
  · rfl

#print axioms inject
theorem base_of_header {x : X}
    (h : (ShrincsGolfCandidate.S2795.Wire.unpackWord x 0).toNat % 4096 < 256) :
    ∀ p b, x = packet p b → p.kind = 0 := by
  intro p b e
  rw [e, wire p b 0 (by decide)] at h
  simp only [words, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fits p b)] at h
  have dec (k z : ℕ) (hk : k < 16) (a : (256 * (k + 16*z)) % 4096 < 256) : k = 0 := by
    omega
  exact Fin.ext (dec p.kind.val _ p.kind.isLt h)

variable {V : Type} (f : Prepare) (decode : ℕ → BitVec 256 → V)
  (combine : ℕ → Runs V → Runs V → Runs Body)

def rules : Rules X Body V where
  tip := T.tip f
  addr k := packet (T.producer k)
  decode := decode
  combine := combine

theorem actual (j : T.Site) (a b : Trees.Shape) (g : G) :
    (T.rules f decode combine).select j.val a b (T.reserve j) (fun x => g x.val) =
    (T.rules f decode combine).calls g j.val a b :=
  Rules.select_eq _ _ _ _ _ _ (T.tip_eq f j) (T.below j)

#print axioms actual
#print axioms below
#print axioms tip_eq
end Tree
end
end Uniform2752.JoinProducer
