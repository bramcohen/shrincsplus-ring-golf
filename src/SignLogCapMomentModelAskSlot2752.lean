import SignLogCapNondraw2752

/-! Packet equations at the model's child, scratch and final slots.
See docs/reduction/SharedHTModelAskSlot2752.md. -/

namespace Uniform2752.GiveUp.LogRows.Orders
open Alias29.Shortage (Ans)
open ShrincsGolfCandidate.Match (disc)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

namespace TreeModel

theorem singleTip_ask_final {Q V : Type} [DecidableEq V] (cap : ℕ)
    (packet : Fin cap ↪ Q) (dec : Ans → V)
    (low : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (words : Fin cap → Ans) (k : Fin cap) :
    (singleTip cap packet dec low).ask ((singleTip cap packet dec low).outSlot k) words =
      some (packet k) := rfl

section Double
variable {Q V : Type} [DecidableEq V] {cap : ℕ}
  (first : Fin cap ↪ Q) (second : Fin cap → Ans → Q)
  (inj : ∀ k j a b, second k a = second j b → k = j)
  (apart : ∀ k j a, first k ≠ second j a)
  (dec : Ans → V) (low : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)

theorem doubleTip_ask_scratch (words : Fin (cap+cap) → Ans) (k : Fin cap) :
    (doubleTip cap first second inj apart dec low).ask (embAddLeft cap cap k) words =
      some (first k) := by
  simp [doubleTip,k.isLt]

theorem doubleTip_ask_final (words : Fin (cap+cap) → Ans) (k : Fin cap) :
    let T := doubleTip cap first second inj apart dec low
    T.ask (T.outSlot k) words = some (second k (words (embAddLeft cap cap k))) := by
  have outside : ¬ cap + k.val < cap := by omega
  simp [doubleTip,outside]

end Double

section Join
variable {Q V : Type} [DecidableEq V] {old cap : ℕ}
  (test : V → V → Bool) (fits : old ≤ cap) (L R : TreeModel Q V)
  (apart : Disjoint L.region R.region) (packet : V × V ↪ Q)
  (separate : Disjoint (L.region ∪ R.region) (Set.range packet))
  (dec : Ans → V) (low : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)

abbrev joinLeftSlots (L R : TreeModel Q V) (cap : ℕ) : Fin L.T ↪ Fin (L.T+R.T+cap) :=
  (embAddLeft L.T R.T).trans (embAddLeft (L.T+R.T) cap)

abbrev joinRightSlots (L R : TreeModel Q V) (cap : ℕ) : Fin R.T ↪ Fin (L.T+R.T+cap) :=
  (embAddRight L.T R.T).trans (embAddLeft (L.T+R.T) cap)

theorem joinNode_ask_left (words : Fin (L.T+R.T+cap) → Ans) (k : Fin L.T) :
    let T := joinNode test old cap fits L R apart packet separate dec low
    T.ask (joinLeftSlots L R cap k) words = L.ask k (words ∘ joinLeftSlots L R cap) := by
  simp [joinNode,joinLeftSlots,Function.Embedding.trans_apply,k.isLt]

theorem joinNode_ask_right (words : Fin (L.T+R.T+cap) → Ans) (k : Fin R.T) :
    let T := joinNode test old cap fits L R apart packet separate dec low
    T.ask (joinRightSlots L R cap k) words = R.ask k (words ∘ joinRightSlots L R cap) := by
  have outside : ¬ L.T + k.val < L.T := by omega
  have inside : L.T + k.val < L.T+R.T := Nat.add_lt_add_left k.isLt _
  simp [joinNode,joinRightSlots,Function.Embedding.trans_apply,outside,inside]

theorem joinNode_ask_final (words : Fin (L.T+R.T+cap) → Ans) (k : Fin cap) (xs ys : List V)
    (left : L.evalSlot (words ∘ joinLeftSlots L R cap) = some xs)
    (right : R.evalSlot (words ∘ joinRightSlots L R cap) = some ys) :
    let T := joinNode test old cap fits L R apart packet separate dec low
    T.ask (T.outSlot k) words =
      (((disc test xs ys (stopStep xs ys)).take cap)[k.val]?).map packet := by
  have pastL : ¬ L.T+R.T+k.val < L.T := by omega
  have pastR : ¬ L.T+R.T+k.val < L.T+R.T := by omega
  simp [joinNode,joinLeftSlots,joinRightSlots,pastL,pastR,left,right]

end Join

end TreeModel

namespace RootModel

theorem ask_at_left {Q V : Type} {i : Fin 4} (M : RootModel Q V i) (words : Fin M.T → Ans)
    (k : Fin M.left.T) : M.ask (M.eL k) words = M.left.ask k (words ∘ M.eL) := by
  simp [ask,k.isLt]

theorem ask_at_right {Q V : Type} {i : Fin 4} (M : RootModel Q V i) (words : Fin M.T → Ans)
    (k : Fin M.right.T) : M.ask (M.eR k) words = M.right.ask k (words ∘ M.eR) := by
  have outside : ¬ M.left.T+k.val < M.left.T := by omega
  simp [ask,outside]

end RootModel

#print axioms TreeModel.joinNode_ask_final
#print axioms TreeModel.doubleTip_ask_final
end
end Uniform2752.GiveUp.LogRows.Orders
