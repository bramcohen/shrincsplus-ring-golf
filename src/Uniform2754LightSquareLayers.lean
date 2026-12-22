import Uniform2754LightSlotReads

/-! The closed first successor uses only ten layers of each input cube. -/
namespace WarmCore.Intake.Light.Stream

set_option maxRecDepth 4096
set_option exponentiation.threshold 65536

variable {A B X Y : Cube} {u q e t : Nat}

theorem rootSlots_layers (a : ∀ l, l < 10 → A l = X l) :
    rootSlots ⟨u,q,e,t,A,B⟩ = rootSlots ⟨u,q,e,t,X,Y⟩ := by
  rw [rootSlots_eq, rootSlots_eq, state_one_fast, state_one_fast]
  apply clip_congr
  intro l i g F G hl
  simp only [rank0Fast, rootTerm, Setup.stage, if_true, pairs, a l hl]

theorem slotSquare_layers (a : ∀ l, l < 10 → A l = X l) (b : ∀ l, l < 10 → B l = Y l)
    (ok : slotSquare ⟨u,q,e,t,A,B⟩ = true) :
    slotSquare ⟨u,q,e,t,X,Y⟩ = true := by
  unfold slotSquare at ok ⊢
  apply List.all_eq_true.mpr
  intro l hl
  have bound : l < min q 9 + 1 := List.mem_range.mp hl
  have row := List.all_eq_true.mp ok l hl
  apply List.all_eq_true.mpr
  intro i hi
  have cellOK := List.all_eq_true.mp row i hi
  rw [rootSlots_layers (Y := Y) a] at cellOK
  have layers : bounds (Setup.stage ⟨u,q,e,t,A,B⟩ 1) l =
      bounds (Setup.stage ⟨u,q,e,t,X,Y⟩ 1) l := by
    funext n j
    change Packet.bound (B l n j) l = Packet.bound (Y l n j) l
    rw [b l (by omega)]
  unfold bankGuard at cellOK
  rw [layers] at cellOK
  exact cellOK

#print axioms slotSquare_layers
end WarmCore.Intake.Light.Stream
