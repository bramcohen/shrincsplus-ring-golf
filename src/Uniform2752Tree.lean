import Uniform2752Network
namespace Uniform2752.Reuse.Tree
open ShrincsGolfCandidate.Match Uniform2752.Residues Uniform2752.Clash Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {Ω A B : Type} {l : ℕ} {p : ℝ}

def valid (n : ℕ) (xs : List A) := xs.Nodup ∧ xs.length = n

structure Wiring (j : Node Ω l p) (left : Ω → List A) (right : Ω → List B) where
  tag : (A ⊕ B) ↪ j.γ
  connect : ∀ o, valid j.n (left o) → valid j.n (right o) →
    List.ofFn (fun x => j.address (j.split o).1 (.inl x)) =
      (left o).map (fun x => tag (.inl x)) ∧
    List.ofFn (fun x => j.address (j.split o).1 (.inr x)) =
      (right o).map (fun x => tag (.inr x))

theorem Wiring.ready {j : Node Ω l p} {L : Ω → List A} {R : Ω → List B}
    (w : Wiring j L R) (o : Ω) (h : valid j.n (L o)) (k : valid j.n (R o)) : j.ready o := by
  obtain ⟨e,f⟩ := w.connect o h k
  have hl := List.nodup_ofFn.mp (e.symm ▸ h.1.map (w.tag.injective.comp Sum.inl_injective) :
    (List.ofFn (fun x => j.address (j.split o).1 (.inl x))).Nodup)
  have hr := List.nodup_ofFn.mp (f.symm ▸ k.1.map (w.tag.injective.comp Sum.inr_injective) :
    (List.ofFn (fun x => j.address (j.split o).1 (.inr x))).Nodup)
  have dis : ∀ x y, j.address (j.split o).1 (.inl x) ≠ j.address (j.split o).1 (.inr y) := by
    intro x y eq
    have le : j.address (j.split o).1 (.inl x) ∈ (L o).map (fun a => w.tag (.inl a)) := by
      rw [← e]; exact List.mem_ofFn.mpr ⟨x,rfl⟩
    have ri : j.address (j.split o).1 (.inr y) ∈ (R o).map (fun a => w.tag (.inr a)) := by
      rw [← f]; exact List.mem_ofFn.mpr ⟨y,rfl⟩
    obtain ⟨a,_,ea⟩ := List.mem_map.mp le
    obtain ⟨b,_,eb⟩ := List.mem_map.mp ri
    exact Sum.inl_ne_inr (w.tag.injective (ea.trans (eq.trans eb.symm)))
  rintro (x|x) (y|y) eq
  · exact congrArg Sum.inl (hl eq)
  · exact False.elim (dis x y eq)
  · exact False.elim (dis y x eq.symm)
  · exact congrArg Sum.inr (hr eq)

inductive Shape where
  | leaf (n : ℕ)
  | join (m n t : ℕ) (a b : Shape)

def rate (i : Fin 3) : ℝ := 4093 / 2^(Uniform2752.JoinTails.exponent i + 12)

def Step (i : Fin 3) (m n t k : ℕ) :=
  ∀ l, l = 119 ∨ l = 120 → ∀ hm : 0 < m, Failed l m n t hm ≤ k * rate i

inductive Cert (i : Fin 3) : Shape → ℕ → ℕ → ℕ → Prop where
  | leaf (n : ℕ) : Cert i (.leaf n) n 0 0
  | join {a b m n t x y u v k} (l : Cert i a n x u) (r : Cert i b n y v)
      (s : Step i m n t k) : Cert i (.join m n t a b) t (x+y+k) (u+v+1)

inductive Run (Ω : Type) : Shape → {α : Type} → (Ω → List α) → Prop where
  | leaf {n A} {xs : Ω → List A} (h : ∀ o, valid n (xs o)) : Run Ω (.leaf n) xs
  | join {a b l p A B} {L : Ω → List A} {R : Ω → List B}
      (j : Node Ω l p) (width : l = 119 ∨ l = 120) (w : Wiring j L R)
      (left : Run Ω a L) (right : Run Ω b R) :
      ∀ out : Ω → List (Fin (131 * 2^l) × Fin (131 * 2^l)),
      (∀ o, ¬j.clash o → out o = j.selected o) →
      Run Ω (.join j.m j.n j.T a b) out
#print axioms Uniform2752.Reuse.Tree.Wiring.ready
end
end Uniform2752.Reuse.Tree
