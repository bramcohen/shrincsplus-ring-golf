import ReaderOwnerInversion2752

/-! The seven terminal maps and quarter endpoint. See ReaderOwnerInversion2752.md. -/
noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

variable {Q : Type} {s : Shape}

def unaryView (l : Option (List Endpoint)) (f : Endpoint → Endpoint) : Option (List Endpoint) :=
  match l with
  | none => none
  | some xs =>
    let ys := xs.map f
    if ys.Nodup then some ys else none

theorem unaryView_inv {l : Option (List Endpoint)} {f : Endpoint → Endpoint}
    {xs : List Endpoint} (ok : unaryView l f = some xs) :
    ∃ ys, l = some ys ∧ xs = ys.map f := by
  cases l with
  | none => cases ok
  | some ys =>
    refine ⟨ys,rfl,?_⟩
    unfold unaryView at ok
    dsimp only at ok
    split at ok
    · exact (Option.some.inj ok).symm
    · contradiction

theorem oneLink {K : Kit Endpoint s menuDec} {same : s.old = s.cap} {done : s.extra = []}
    {e : (K.Port ⊕ Endpoint) ↪ Q} {z : Q → Ans} {xs : List Endpoint}
    (ok : ((K.unary same done menuDec menu_low).build e).tree.evalPhys z = some xs) :
    ∃ ys, (K.build (lhs e)).tree.evalPhys z = some ys ∧
      xs = ys.map (fun x => menuDec (z (rhs e x))) :=
  unaryView_inv (l := (K.build (lhs e)).tree.evalPhys z)
    (f := fun x => menuDec (z (rhs e x))) ok

def linkEnd (a : Atom → Ans) (row : Fin 2) (site : Fin 256) (x : Endpoint) : Endpoint :=
  let u := fun (d : Fin 8) (y : Endpoint) => menuDec (a (.ring row site d 0 y 0))
  u 0 (u 1 (u 2 (u 3 (u 4 (u 5 (u 6 x))))))

theorem seven_inv (K : Kit Endpoint s menuDec) (same : s.old = s.cap) (done : s.extra = [])
    {i n r : ℕ} (row : Fin 2) (site : Fin 256)
    (base : (if row.val = 1 then site.val else 2*site.val) = i)
    (rank : (if row.val = 1 then 0 else 8) = r)
    (b : Named K.Port i n r) (pos : 0 < n) (e : Atom ↪ Q) (z : Q → Ans)
    {xs : List Endpoint}
    (ok : ((seven K same done).build ((Named.finish row site base rank b pos).run.trans e)).tree.evalPhys z =
      some xs) :
    ∃ ys, (K.build (b.run.trans e)).tree.evalPhys z = some ys ∧
      xs = ys.map (linkEnd (z ∘ e) row site) := by
  dsimp only [seven] at ok
  obtain ⟨x₁,h₁,rfl⟩ := oneLink ok
  obtain ⟨x₂,h₂,rfl⟩ := oneLink h₁
  obtain ⟨x₃,h₃,rfl⟩ := oneLink h₂
  obtain ⟨x₄,h₄,rfl⟩ := oneLink h₃
  obtain ⟨x₅,h₅,rfl⟩ := oneLink h₄
  obtain ⟨x₆,h₆,rfl⟩ := oneLink h₅
  obtain ⟨ys,h₇,rfl⟩ := oneLink h₆
  refine ⟨ys,h₇,?_⟩
  simp only [List.map_map] <;> rfl

def quarterEnd (a : Atom → Ans) (load : Inputs) (j : Fin 256) (k : Fin 5) : Endpoint :=
  linkEnd a 1 j (menuDec (a (.ring 1 j 7 k (load j).1 (load j).2)))

theorem quarter_inv (load : Inputs) (j : Fin 256) (e : Atom ↪ Q) (z : Q → Ans)
    {xs : List Endpoint}
    (ok : (quarter.build ((quarterAt load j).run.trans e)).tree.evalPhys z = some xs) :
    xs = List.ofFn (quarterEnd (z ∘ e) load j) := by
  let b : Named (Fin 5) j.val 1 0 :=
    { run := ⟨fun k => .ring 1 j 7 k (load j).1 (load j).2,by intro x y eq; cases eq; rfl⟩
      span := fun _ => ⟨Nat.le_refl _,Nat.lt_succ_self _⟩
      bound := fun _ => Nat.le_refl _ }
  obtain ⟨ys,head,out⟩ := seven_inv (Kit.single 5 menuDec menu_low) rfl rfl
    1 j rfl rfl b (by decide) e z ok
  let vals := List.ofFn fun k : Fin 5 => menuDec (z (e (.ring 1 j 7 k (load j).1 (load j).2)))
  change (if vals.Nodup then some vals else none) = some ys at head
  split at head
  · have eq := Option.some.inj head
    rw [out,← eq]
    unfold vals
    rw [List.map_ofFn] <;> rfl
  · contradiction

#print axioms unaryView_inv
#print axioms oneLink
#print axioms seven_inv
#print axioms quarter_inv
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
end
