import Uniform2754TransportBottomDriverRecognize
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

variable {K A : Type} (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (r : K × Coord → Bool)

/-- Only dependencies internal to the selected menu. A quarter nonce is a
boundary value. A half pair requires both child endpoints. -/
def availableInputs : K × Coord → Prop
  | (k,.inl (b,c,d)) => if h : d.val < 7 then r (k,.inl (b,c,⟨d.val+1,by omega⟩)) = true
      else False
  | (k,.inr (b,d)) => if h : d.val+1 < 7 then r (k,.inr (b,⟨d.val+1,h⟩)) = true
      else r (k,.inl (b,false,0)) = true ∧ r (k,.inl (b,true,0)) = true

def Forward := ∀ j, availableInputs r j → r j = true

theorem quarter_ready (k : K) (b c : Bool) (d : Fin 8)
    (clear : unavailable a r (tok (pick (pick (a k).chosen b) c)) (quarter a k b c d) = none) :
    r (k,.inl (b,c,d)) = true := by
  let j := (k,Sum.inl (β:=Bool × Fin 7) (b,c,d))
  let s := (a k).q b c
  change (if r j = false ∧ (slot s s.selected).val = s.selected then some j else none) = none at clear
  rw [slot_val s s.mem] at clear
  cases h : r j with
  | true => rfl
  | false => simp [h] at clear

theorem half_ready (k : K) (b : Bool) (d : Fin 7)
    (clear : unavailable a r (pick (a k).chosen b) (half a k b d) = none) :
    r (k,.inr (b,d)) = true := by
  let j : K × Coord := (k,.inr (b,d))
  let s := (a k).h b
  change (if r j = false ∧ (slot s s.selected).val = s.selected then some j else none) = none at clear
  rw [slot_val s s.mem] at clear
  cases h : r j with
  | true => rfl
  | false => simp [h] at clear

theorem clear_inputs (j : K × Coord) (mid : middle (chosen a j))
    (clear : w.firstMissing a u r (w.read (chosen a j)) = none) :
    availableInputs r j := by
  rcases j with ⟨k,⟨b,c,d⟩|⟨b,d⟩⟩
  · by_cases h : d.val < 7
    · simp only [chosen,dif_pos h,read,firstMissing,missing] at clear
      simp only [availableInputs,dif_pos h]
      change unavailable a r _ (w.fields a u.fallback (w.field (.q k b c ⟨d.val,h⟩))) = none at clear
      rw [fields_eq] at clear
      exact quarter_ready a r k b c _ clear
    · simp [chosen,h,middle] at mid
  · by_cases h : d.val+1 < 7
    · simp only [chosen,dif_pos h,read,firstMissing,missing] at clear
      simp only [availableInputs,dif_pos h]
      change unavailable a r _ (w.fields a u.fallback (w.field (.h k b ⟨d.val+1,h⟩))) = none at clear
      rw [fields_eq] at clear
      exact half_ready a r k b _ clear
    · simp only [chosen,dif_neg h,read,firstMissing,missing] at clear
      simp only [availableInputs,dif_neg h]
      have both {B : Type} {l v : Option B} (e : l.or v = none) : l = none ∧ v = none := by
        cases l <;> simp_all
      obtain ⟨l,v⟩ := both clear
      change unavailable a r _ (w.fields a u.fallback (w.field (.pair k b false))) = none at l
      change unavailable a r _ (w.fields a u.fallback (w.field (.pair k b true))) = none at v
      rw [fields_eq] at l v
      exact ⟨quarter_ready a r k b false 0 l,quarter_ready a r k b true 0 v⟩

#print axioms clear_inputs
end
end Uniform2754.Menu.Transport.QueueSite.Layout
