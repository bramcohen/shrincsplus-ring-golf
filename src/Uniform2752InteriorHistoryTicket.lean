import Uniform2752InteriorHistoryVectors

/-! Isolate the vector coordinates of the whole ticket draw.
After fixing cores, terminal columns and remaining bits, the
helper injections can be chosen separately for each block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law
open Finset Contacts PhysicalRanks Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev NonVector (k : Fin 3) := Core k × Column × Event.Other k

def splitVector (k : Fin 3) : Ticket ≃ NonVector k × Vector11 :=
  (draw k).trans
    ⟨fun z => ((z.1,z.2.2),z.2.1),fun z => (z.1.1,z.2,z.1.2),fun _ => rfl,fun _ => rfl⟩

abbrev Outside (k : Fin 3) (q : ℕ) := (Fin q → NonVector k) × NonVector k
abbrev Inside (q : ℕ) := (Fin q → Vector11) × Vector11

def splitAll (k : Fin 3) (q : ℕ) : Bucket q × Ticket ≃ Outside k q × Inside q where
  toFun p := ((fun l => (splitVector k (p.1 l)).1,(splitVector k p.2).1),
    (fun l => (splitVector k (p.1 l)).2,(splitVector k p.2).2))
  invFun z := (fun l => (splitVector k).symm (z.1.1 l,z.2.1 l),
    (splitVector k).symm (z.1.2,z.2.2))
  left_inv p := by simp
  right_inv z := by simp

variable {q : ℕ} {k : Fin 3}

theorem ticket_split (k : Fin 3) (g : Bucket q → Ticket → ℚ) :
    avg (fun a => avg (g a)) = avg (fun o : Outside k q =>
      avg (fun a : Fin q → Vector11 => avg (fun r : Vector11 =>
        Function.uncurry g ((splitAll k q).symm (o,a,r))))) := by
  refine (avg_prod (Function.uncurry g)).symm.trans ?_
  rw [avg_equiv (splitAll k q),avg_prod]
  exact congrArg avg (funext fun o => avg_prod _)

theorem avg_times {X : Type} [Fintype X] (g : X → ℚ) (c : ℚ) :
    avg (fun x => g x * c) = avg g * c := by
  unfold avg
  rw [← sum_mul,div_mul_eq_mul_div]

theorem vector_bound {T : Fin 11 → Type} [∀ i, Fintype (T i)]
    (label : Outside k q → ∀ i, T i → Fin q)
    (inj : ∀ o i, Function.Injective (label o i))
    (test : ∀ i, Digit i → (T i → Digit i) → ℚ)
    (g : Bucket q → Ticket → ℚ) (rest : Outside k q → ℚ)
    (hit : ∀ o a r, Function.uncurry g ((splitAll k q).symm (o,a,r)) ≤
      (∏ i, test i (r i) (fun x => a (label o i x) i)) * rest o) :
    avg (fun a => avg (g a)) ≤ avg rest *
      ∏ i, avg (fun v : T i → Digit i => avg (fun t => test i t v)) := by
  rw [ticket_split k,← avg_times]
  refine avg_mono fun o => ?_
  have h := avg_mono fun a => avg_mono (hit o a)
  simp_rw [avg_times] at h
  rw [vector_law (label o) (inj o) test,mul_comm _ (rest o)] at h
  exact h

#print axioms ticket_split
#print axioms avg_times
#print axioms vector_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law
