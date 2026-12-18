import History
set_option maxHeartbeats 5000000
namespace Placement
open Short2755.Primary.HistoryPay
variable {U n r : ℕ} {T : Type} [Fintype T]

def step (b : Fin 2) (x : Fin 2049) : Fin 2049 :=
  ⟨(2*x.val + b.val)%2049, Nat.mod_lt _ (by decide)⟩

theorem cancel (b : Fin 2) : Function.Injective (step b) := by
  intro x y e
  have h : 2*x.val+b.val ≡ 2*y.val+b.val [MOD 2049] := congrArg Fin.val e
  have k := (h.add_right_cancel' b.val).mul_left 1025
  rw [Nat.ModEq] at k
  apply Fin.ext
  omega

def run (bits : Fin r → Fin 2) : Fin 2049 → Fin 2049 :=
  (List.ofFn bits).foldl (fun f b => step b ∘ f) id

theorem reverses (bits : Fin r → Fin 2) : Function.Injective (run bits) := by
  suffices ∀ (bs : List (Fin 2)) (f : Fin 2049 → Fin 2049), Function.Injective f →
      Function.Injective (bs.foldl (fun g b => step b ∘ g) f) from
    this (List.ofFn bits) id Function.injective_id
  intro bs
  induction bs with
  | nil => exact fun f hf => hf
  | cons b bs ih => exact fun f hf => ih _ ((cancel b).comp hf)

-- Fin 4 holds the first two bits of block 13. T can include the
-- remaining leaf bits, words and any unused independent route bits.
abbrev Tape (U n r : ℕ) (T : Type) :=
  (Fin U × Fin n) × Fin 4 × ((Fin r → Fin 2) × T)
def profileKey (land : Fin U × Fin n → Fin 2049) (x : Tape U n r T) :=
  (run x.2.2.1 (land x.1),x.2.1)

theorem profileCap (land : Fin U × Fin n → Fin 2049)
    (cfg : (U = 16 ∧ n = 128 ∧ r = 34) ∨ (U = 32 ∧ n = 64 ∧ r = 35))
    (inj : Function.Injective land)
    (S : Finset (Tape U n r T)) (P : Finset (Fin 2049 × Fin 4))
    (incl : ∀ c ∈ S, profileKey land c ∈ P) :
    S.card * 8192 ≤ P.card * Fintype.card (Tape U n r T) := by
  have bound := product S P (profileKey land) (fun c => c.2.2) incl (by
    rintro ⟨a,b,t⟩ ⟨a',b',t'⟩ e h
    change t = t' at h
    subst t'
    simp only [profileKey,Prod.mk.injEq] at e
    rw [inj (reverses t.1 e.1),e.2])
  apply (Nat.mul_le_mul_right 8192 bound).trans
  simp only [Tape,Fintype.card_prod,Fintype.card_fin]
  rcases cfg with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> apply le_of_eq <;> ring
#print axioms profileCap
end Placement
