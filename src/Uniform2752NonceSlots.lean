import Uniform2752ReaderPopulationGrid

/-! Construct both embeddings from the decoded middle query and sign windows. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

variable {P : Type} [Fintype P] {N : ℕ}

def Paid (star sign : Fin N → Prop) (i : Fin N) :=
  sign i ∧ 3115008 ≤ i.val ∧ ∀ j : Fin N,
    i.val - 3115008 ≤ j.val → j.val < i.val → star j

theorem charge (star sign mid : Fin N → Prop) (decode : Fin N → Option P)
    (atSign : P → Fin N) (launch : P → Fin 15)
    (apart : ∀ i, sign i → ¬ star i)
    (unique : ∀ p q, atSign p = atSign q → launch p = launch q → p = q)
    (reached : ∀ p, Paid star sign (atSign p) ∨ ∃ u, mid u ∧ decode u = some p) :
    119808 * (Fintype.card P : ℚ) ≤ (Fintype.card {i // star i} : ℚ) +
      119808 * (Fintype.card {i // mid i} : ℚ) := by
  let B := {i // Paid star sign i}
  let slot : B × Fin 3115008 → {i // star i} := fun x => by
    have h := x.1.property.2.1
    have l := x.1.val.isLt
    have r := x.2.isLt
    let j : Fin N := ⟨x.1.val.val - 3115008 + x.2.val, by omega⟩
    exact ⟨j, x.1.property.2.2 j (by dsimp [j]; omega) (by dsimp [j]; omega)⟩
  have sep (a b : B) (x y : Fin 3115008)
      (e : slot (a,x) = slot (b,y)) : b.val.val ≤ a.val.val := by
    have eq := congrArg (fun z : {i // star i} => z.val.val) e
    change a.val.val - 3115008 + x.val = b.val.val - 3115008 + y.val at eq
    have ha := a.property.2.1
    by_contra h
    exact apart a.val a.property.1 (b.property.2.2 a.val (by omega) (by omega))
  have inj : Function.Injective slot := by
    rintro ⟨a,x⟩ ⟨b,y⟩ e
    have ab := sep a b x y e
    have ba := sep b a y x e.symm
    have same : a = b := Subtype.ext (Fin.ext (le_antisymm ba ab))
    subst b
    have eq := congrArg (fun z : {i // star i} => z.val.val) e
    change a.val.val - 3115008 + x.val = a.val.val - 3115008 + y.val at eq
    exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel eq))
  have existsPlace (p : P) :
      ∃ t : {i // mid i} ⊕ (B × Fin 26), match t with
        | .inl u => decode u.val = some p
        | .inr b => atSign p = b.1.val ∧ (launch p).val = b.2.val := by
    rcases reached p with h | ⟨i,m,e⟩
    · exact ⟨.inr (⟨atSign p,h⟩,⟨(launch p).val, by omega⟩),rfl,rfl⟩
    · exact ⟨.inl ⟨i,m⟩,e⟩
  choose place spec using existsPlace
  have pinj : Function.Injective place := by
    intro p q e
    have hp := spec p
    have hq := spec q
    rw [e] at hp
    generalize hx : place q = t at hp hq
    cases t with
    | inl u => exact Option.some.inj (hp.symm.trans hq)
    | inr b => exact unique p q (hp.1.trans hq.1.symm) (Fin.ext (hp.2.trans hq.2.symm))
  exact slot_count (M := {i // mid i}) (R := B) ⟨place,pinj⟩ ⟨slot,inj⟩

#print axioms charge
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
