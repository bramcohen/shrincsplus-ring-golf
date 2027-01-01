import HeavyNearSize2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

open Donor
open _root_.Uniform2752.Heavy.Middle.Contact (bits)

variable (x : Core k) (S : Finset (Fin q)) {M X I : Type} [Fintype X] [DecidableEq X]
  {E : X → X → Prop} {b : X → ℚ} {e : X → X → ℚ} {R A : Finset X}
  (r : RecordProcess M (Fin q) X E b e R A)
  (v : Data) (l : Timeline) (g : Setting) (w : Fin 11 → Read.Word) (y : History l g)

theorem with_near (near : Bool) (ok : ∀ z, (y z).2 ∈ pool v k z (l z) (g z) (w z))
    (terms : Finset I) (names : I → Fin r.n → Fin q)
    (tapes : I → Fin q → Tape k) (weight : I → ℚ)
    (W : (Fin r.n → Fin q) → Fin q → Finset (Tape k))
    (hit : ∀ a ∈ terms, ∀ i, tapes a i ∈ W (names a) i)
    (grouped : ∀ f a, (∑ j ∈ terms with names j = f ∧ tapes j = a, weight j) ≤
      ∏ i, μ k S i (a i))
    (tested : (Fin r.n → Fin q) → Fin q → Bool)
    (sub : ∀ f ∈ terms.image names, ∀ i, W f i ⊆ supportSet k x S i)
    (C : ∀ f ∈ terms.image names, ∀ i, Cover k S i (tested f i) (W f i)
      (charges (events r) r.s f i))
    (mem : ∀ f, ∀ h : f ∈ terms.image names, ∃ o : Labels l g q,
      (∀ z a, ∀ i ∈ localBits z (l z) (g z) (w z) (y z) a, 4*z.val+i.val ∈ (C f h (o z a)).U) ∧
      (near = true → Bonus k l g w y o (fun i => (C f h i).U))) :
    ∑ j ∈ terms, weight j ≤ r.total *
      (bits (plan v k l g) * ((1/2:ℚ)^near.toNat / 2^(lengthRead l g w y))) := by
  have eq (u : ℚ) (L : ℕ) : u * ((1/2:ℚ)^near.toNat / 2^L) = u / 2^(L+near.toNat) := by
    rw [div_pow,one_pow,pow_add,mul_comm ((2:ℚ)^L),div_mul_eq_div_div,← mul_div_assoc,mul_one_div]
  rw [eq]
  let m := fun f i => if h : f ∈ terms.image names then (C f h i).m else 0
  refine records k x S r _ _ terms names tapes weight W hit grouped m tested ?_ sub ?_
  · intro f hf
    obtain ⟨o,h,extra⟩ := mem f hf
    refine count k v l g w y ok o (fun i => (C f hf i).U) (m f) h ?_ near extra
    intro i
    simpa only [m,dif_pos hf] using (C f hf i).size
  intro f hf i
  simpa only [m,dif_pos hf] using (C f hf i).steps


end Target.Owners

#print axioms Target.Owners.with_near
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
