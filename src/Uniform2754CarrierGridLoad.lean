import Uniform2754CarrierGridReceipt

/-! The exponents at one total load share their sample projections. -/
namespace Uniform2754.CarrierGrid
open Alias29.FastRows

def Load (b a : Nat) (xs : Runs Nat) (words : Nat → Nat → Nat) : Prop :=
  ∃ p : Nat → Runs Point,
    (∀ s : Nat, s < 16 → project b (fun i => s.testBit i.val) xs = p s) ∧
    ∀ k : Nat, k ≤ a → Receipt (radix b) k (a-k) p (words k)

theorem load_congr {b c a : Nat} {xs : Runs Nat} {words : Nat → Nat → Nat}
    (hr : radix b = radix c) (hl : lookup b = lookup c) (hc : cap b = cap c)
    (ok : Load b a xs words) : Load c a xs words := by
  have same (m : Fin 4 → Bool) : project c m xs = project b m xs := by
    simp only [project,row,Alias29.FastEnd.fields,cnt,chunk,packed,hr,hl,hc]
  obtain ⟨p,hp,hw⟩ := ok
  refine ⟨p,fun s hs => (same _).trans (hp s hs),?_⟩
  rw [← hr]
  exact hw

theorem samples_congr {b c : Nat} {xs : Runs Nat}
    (hr : radix b = radix c) (hl : lookup b = lookup c)
    (ok : samplesAt b = spread xs) : samplesAt c = spread xs := by
  unfold samplesAt at *
  rwa [← hr,← hl]

#print axioms load_congr
end Uniform2754.CarrierGrid
