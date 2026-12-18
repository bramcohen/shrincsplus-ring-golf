import Uniform2754ImagesDirectPath
namespace Uniform2754.Calls.Wire.Opening
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 5200
set_option exponentiation.threshold 600
variable (h g : Packet → Alias29.Shortage.Ans) (p : Position)
theorem sameChain (j : Fin 2) (i : Fin 256) (e : ∀ k, region p j i k → h k = g k)
    (d : Fin 8) (x : Label) : continueAt h p j i d x = continueAt g p j i d x := by
  rcases d with ⟨d,b⟩
  induction d generalizing x with
  | zero => rw [continueAt,continueAt]
  | succ d ih =>
    rw [continueAt,continueAt,ih]
    have eq : lookup h (unary p j i ⟨d,by omega⟩ x) =
        lookup g (unary p j i ⟨d,by omega⟩ x) :=
      congrArg labelOf (e _ ⟨unary p j i ⟨d,by omega⟩ x,rfl,rfl,rfl,rfl⟩)
    rw [eq]
theorem sameRebuild (r : Ring)
    (e : ∀ k, region r.p r.row r.site k → h k = g k) : rebuild h r = rebuild g r := by
  rw [rebuild,rebuild,sameChain h g _ _ _ e]
  exact congrArg _ (congrArg labelOf (e _ ⟨r,rfl,rfl,rfl,rfl⟩))

theorem sameHalf (w : Width) (i : Fin 128) (x : Base) (t : Fin (HSize w))
    (e : ∀ k, halfRegion p i k → h k = g k) :
    rebuild h (hSite h w p i x t) = rebuild g (hSite g w p i x t) := by
  have q (b : Bool) : rebuild h (qSite w p i x b t) = rebuild g (qSite w p i x b t) := by
    apply sameRebuild
    intro k hk
    apply e
    left
    cases b
    · left; exact hk
    · right; exact hk
  rw [hSite,hSite,q false,q true]
  exact sameRebuild h g _ (fun k hk => e k (.inr hk))
#print axioms sameHalf
end
end Uniform2754.Calls.Wire.Opening
