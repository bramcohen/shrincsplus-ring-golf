import Uniform2754IncompleteTerminalRoleBoxes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
local instance : DecidableEq Role := Classical.typeDecidableEq _
variable {X : Type}

def guardTail (T : Finset (Fin n)) (w : Shape n) (i : Fin n) :=
  if i ∈ T then some (w.2 i).bits else none

def hasTails (S T : Finset (Fin n)) (w : Shape n) (heads : Fin n → Role)
    (len : Fin n → ℕ) (e : Shape n) :=
  ∀ i ∈ S, e.2 i ∈ extensions (heads i) (len i) (guardTail T w i)

theorem guardTails (p : ℕ → ℚ≥0 × ℚ≥0) (S T U : Finset (Fin n)) (w : Shape n)
    (heads : Fin n → Role) (len : Fin n → ℕ) (A : Finset X) (E : X → Shape n)
    (sub : T ⊆ S) (two : ∀ i ∈ T, (w.2 i).bits.length = 2)
    (mem : ∀ a ∈ A, hasTails S T w heads len (E a))
    (inj : ∀ a ∈ A, ∀ b ∈ A, (∀ i ∈ S, (E a).2 i = (E b).2 i) → a = b) :
    ∑ a ∈ A, rowFee p S U (E a) ≤
      (∏ i ∈ S, unitFee p (decide (i ∈ U)) (heads i)) * ((1:ℚ)/4)^T.card := by
  refine le_trans (roleBoxes p S U A E
    (fun i => extensions (heads i) (len i) (guardTail T w i))
    (fun i => unitFee p (decide (i ∈ U)) (heads i) * tailPrice (guardTail T w i))
    mem inj (fun _ _ => exSum ..)) ?_
  rw [prod_mul_distrib]
  have h : ∏ i ∈ S, tailPrice (guardTail T w i) = ((1:ℚ)/4)^T.card := by
    rw [←prod_sdiff sub,prod_eq_one (show ∀ i ∈ S \ T,
      tailPrice (guardTail T w i) = 1 from fun i hi => by
        rw [guardTail,if_neg (mem_sdiff.mp hi).2,tailPrice]),one_mul]
    rw [prod_congr rfl (show ∀ i ∈ T, tailPrice (guardTail T w i) = (1:ℚ)/4 from
      fun i hi => by rw [guardTail,if_pos hi,tailPrice,two i hi]; norm_num),prod_const]
  rw [h]

#print axioms guardTails
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
