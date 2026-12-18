import Uniform2754ImagesLeafTrace
namespace Uniform2754.Calls.Wire.Opening
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5500
set_option exponentiation.threshold 600
variable (h g : Table)

theorem chainReads (p : Position) (j : Fin 2) (i : Fin 256) (d : Fin 8) (x : Label)
    (e : ∀ k ∈ recordReads h p j i d x, h k = g k) :
    continueAt h p j i d x = continueAt g p j i d x := by
  rcases d with ⟨d,b⟩
  induction d generalizing x with
  | zero => rw [continueAt,continueAt]
  | succ d ih =>
    rw [recordReads] at e
    let a := unary p j i ⟨d,by omega⟩ x
    have z : lookup h a = lookup g a :=
      congrArg labelOf (e _ (List.mem_cons_self ..))
    rw [continueAt,continueAt,←z]
    exact ih _ _ (fun k hk => e k (.tail _ hk))

theorem ringReads (r : Ring) (e : ∀ k ∈ traceRing h r,h k = g k) :
    rebuild h r = rebuild g r := by
  have z : lookup h r = lookup g r :=
    congrArg labelOf (e _ (List.mem_cons_self ..))
  rw [rebuild,rebuild,←z]
  exact chainReads h g _ _ _ _ _ (fun k hk => e k (.tail _ hk))
#print axioms ringReads
end
end Uniform2754.Calls.Wire.Opening
