import Uniform2752FailureMask
import Uniform2752PacketClassifier
namespace Uniform2752.Reuse.Mask
open ShrincsGolf Finset
open Short2755.Primary.RootGame.FitsCert
open Alias29.U2752.PacketClassifier (classifyQuery PacketKind)
open scoped Classical
noncomputable section
set_option autoImplicit false
inductive Addr where
 | top (t : Fin 412)
 | suffix (s : Tail)
 | branch (b : Branch)
 | leaf (p : P)
 deriving DecidableEq
def Addr.rank : Addr → ℕ
 | .top _ => 3
 | .suffix _ => 2
 | .branch _ => 1
 | .leaf _ => 0
structure Classes where
 row : Query → Option Addr
 G : Set Query
 hG : ∀ q ∈ G, row q = none
namespace Classes
variable (C : Classes) {D : Finset Query}
def F (a : Addr) : Set D :=
 {q | q.1 ∈ C.G ∨ (∃ b, C.row q.1 = some b ∧ a.rank < b.rank) ∨ C.row q.1 = some a}
def rowLayout {A : Type} (f : A → Addr) (hf : Function.Injective f)
    (hr : ∀ a b, (f a).rank = (f b).rank) : RowLayout D A where
 J a := {q : D // C.row q.1 = some (f a)}
 block a := Function.Embedding.subtype _
 F a := C.F (f a)
 own a j := Or.inr (Or.inr j.2)
 apart a b hne j := by
  have hj : C.row ((Function.Embedding.subtype _ j : D) : Query) = some (f a) := j.2
  rintro (hG | ⟨c, hc, hlt⟩ | hb)
  · exact absurd (C.hG _ hG) (by rw [hj]; simp)
  · rw [hj] at hc; cases hc; rw [hr b a] at hlt; exact lt_irrefl _ hlt
  · rw [hj] at hb; exact hne (hf (Option.some.inj hb).symm)
theorem mem_F_of_higher {a b : Addr} (h : a.rank < b.rank) (q : D) (hq : C.row q.1 = some b) :
 q ∈ C.F a := Or.inr (Or.inl ⟨b, hq, h⟩)
theorem not_mem_F_lower {a b : Addr} (h : b.rank < a.rank) (q : D) (hq : C.row q.1 = some b) :
  q ∉ C.F a := by
 rintro (hG | ⟨c, hc, hlt⟩ | ha)
 · exact absurd (C.hG _ hG) (by rw [hq]; simp)
 · rw [hq] at hc; cases hc; omega
 · rw [hq] at ha; cases ha; exact lt_irrefl _ h
end Classes
def treeAddr (l n : ℕ) : Option Addr :=
 if l = 2 then
  if h : n < 412 then some (.top ⟨n, h⟩) else none
 else if l = 1 then
  if h : n < 512 * 412 then
   some (.suffix (⟨n % 512, Nat.mod_lt _ (by decide)⟩, ⟨n / 512, by omega⟩))
  else none
 else if l = 0 then
  if h : n % 1024 < 992 ∧ n / 1024 < 512 * 412 then
   some (.branch (⟨n % 1024, h.1⟩, ⟨n / 1024 % 512, Nat.mod_lt _ (by decide)⟩,
    ⟨n / 1024 / 512, by omega⟩))
  else none
 else none
end
end Uniform2752.Reuse.Mask
