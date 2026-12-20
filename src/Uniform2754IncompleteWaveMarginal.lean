import Uniform2754IncompleteWaveBridge
import Uniform2754IncompleteTerminalFiberProduct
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
namespace EarlyCut
open Terminal

def roleMass (a : Role) : ℚ := 1 / 2^a.bits.length

theorem marginalLe (s : Finset (Fin n)) (A : Finset (Shape n)) (m : Fin n → ℚ)
    (sep : ∀ e ∈ A, ∀ w ∈ A, (∀ j ∈ s, e.2 j = w.2 j) → e = w)
    (nn : ∀ j ∈ s, 0 ≤ m j)
    (bound : ∀ j ∈ s, ∀ D : Finset Role, (∀ a ∈ D, ∃ e ∈ A, e.2 j = a) →
      ∑ a ∈ D, roleMass a ≤ m j) :
    ∑ e ∈ A, bits e s ≤ ∏ j ∈ s, m j := by
  let _ : DecidableEq Role := Classical.typeDecidableEq _
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have h : A.card ≤ 1 := card_le_one.mpr (fun e he w hw => sep e he w hw (by simp))
    simpa [bits] using (show (A.card : ℚ) ≤ 1 by exact_mod_cast h)
  | @insert j s hj ih =>
    simp only [bits,prod_insert hj]
    apply fiberProduct A (fun e => e.2 j) (fun e => roleMass (e.2 j))
      (fun e => bits e s) _ _ (fun _ _ => by unfold roleMass; positivity)
      (fun _ _ => prod_nonneg fun _ _ => by positivity)
      (prod_nonneg fun _ h => nn _ (mem_insert_of_mem h))
    · exact fun _ _ _ _ h => congrArg roleMass h
    · intro D sub inj
      have eq := bound j (mem_insert_self ..) (D.image fun e => e.2 j) (by
        intro a ha
        obtain ⟨e,he,rfl⟩ := mem_image.mp ha
        exact ⟨e,sub he,rfl⟩)
      rw [sum_image inj] at eq
      exact eq
    intro D sub fixed
    refine ih D ?_ (fun _ h => nn _ (mem_insert_of_mem h)) ?_
    · intro e he w hw same
      apply sep e (sub he) w (sub hw)
      intro k hk
      rcases mem_insert.mp hk with rfl|h
      · exact fixed e he w hw
      exact same k h
    intro k hk C hc
    apply bound k (mem_insert_of_mem hk) C
    intro a ha
    obtain ⟨e,he,rfl⟩ := hc a ha
    exact ⟨e,sub he,rfl⟩

#print axioms marginalLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
