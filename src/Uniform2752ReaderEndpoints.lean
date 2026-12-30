import Uniform2752MaskOwnerWitness
import Uniform2754ImagesDomain
import Uniform2752ScreenCensus

/-! ReaderRowsLog2752 §§1–3. Only the source table at fixed coordinates
is needed to form the endpoint triples and the HT3 block. -/
namespace Uniform2752.Reuse.Mask.LogRows
open ShrincsGolf Alias29.Shortage Alias29.U2752
open Alias29.U2752.PacketClassifier
open Alias29.U2752.MaskClasses (inG)
open Alias29.U2754.Images
open Uniform2752.CountScreen (newCT)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000

def leaves (l : ℕ) := if l = 3 then 412 else if l = 1 then 992 else 512
abbrev Tri (l : ℕ) := Fin (leaves l) → Fin 3 → Fin (131 * 2^121)
abbrev Opp (l : ℕ) := Fin (leaves l) → Fin (2^128)

def stop (l : ℕ) := if l % 2 = 1 then 41 else 52

def q_end (l n : ℕ) (i : Fin (leaves l)) (j : Fin 3) : Query :=
  (ChainDigit.Address.mk l n i.val (18 + l % 2 + j.val)).query (stop l) 0

def project (z : Ans) : Fin (131 * 2^121) :=
  ⟨z.toNat % 2^121 + 2^121 * (z.toNat / 2^128 % 2^64 % 131), by omega⟩

open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
attribute [local irreducible] frame classifyQuery

variable {D : Finset Query} (hb : Bank.book ⊆ D)

def endpoint (l n : ℕ) (i : Fin (leaves l)) (j : Fin 3) : D :=
  ⟨q_end l n i j, hb (Bank.included rfl)⟩

private theorem preimage_mem (S : Set D) (G : Set Query) (f : Query → PacketKind)
    (inc : ∀ q : D, q.val ∈ G → q ∈ S)
    (eq : G = {q | inG (f q)}) (q : D) (h : inG (f q.val)) : q ∈ S := by
  apply inc
  rw [eq]
  exact h

private theorem fixed_G (q : D) (h : q.val ∈ MaskClasses.classes2752.G) :
    q ∈ (layoutDeep D).fixed :=
  MaskClasses.classes2752.layoutWith_fixed_G D deepAt deep_classes_none q h

private theorem class_set :
    MaskClasses.classes2752.G = {q | inG (classifyQuery q)} := rfl

theorem of_fixed : ∀ q : D, inG (classifyQuery q.val) → q ∈ (layoutDeep D).fixed :=
  preimage_mem (layoutDeep D).fixed MaskClasses.classes2752.G classifyQuery fixed_G class_set

theorem endpoint_fixed (l n : ℕ) (hl : l < 4) (i : Fin (leaves l)) (j : Fin 3) :
    endpoint hb l n i j ∈ (layoutDeep D).fixed := by
  apply of_fixed
  change inG (classifyQuery (q_end l n i j))
  unfold q_end
  rw [classify_chain (ChainDigit.Address.mk l n i.val (18 + l % 2 + j.val)) (stop l) 0 hl (by unfold stop; split <;> omega)]
  exact True.intro

def tau (l n : ℕ) (y : D → Ans) : Tri l :=
  fun i j => project (y (endpoint hb l n i j))

theorem tau_fixed (l n : ℕ) (hl : l < 4) {y z : D → Ans}
    (h : ∀ d ∈ (layoutDeep D).fixed, y d = z d) :
    tau hb l n y = tau hb l n z :=
  by
    unfold tau
    funext i j
    rw [h _ (endpoint_fixed hb l n hl i j)]

def topPacket : PacketKind → Prop
  | .htLeafFirst 3 0 _ | .htLeafAgain 3 0 _ | .htMerkle 3 0 _ _ _ => True
  | _ => False

abbrev J_HT3 (D : Finset Query) := {q : D // topPacket (classifyQuery q.val)}

theorem top_fixed (q : J_HT3 D) : q.val ∈ (layoutDeep D).fixed := by
  apply of_fixed
  suffices ∀ k, topPacket k → inG k from this _ q.property
  intro k
  unfold topPacket
  split <;> simp [inG]

def outCarry (l : ℕ) (pos : 0 < newCT l) (o : Opp l) (i : Fin (leaves l)) :
    Fin (newCT l) := ⟨(o i).val % newCT l, Nat.mod_lt _ pos⟩

end
end Uniform2752.Reuse.Mask.LogRows
