import Alias29BroadCount
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ} (o : Overlay b g)
theorem monoToken (hu : Width u) (j : H) (x : Option Bool) :
    Frame.weightAt u o (RingHom.id ℚ) 2048 2048 j x ≤
      Frame.cell (marks b 2 g) (2:ℚ) j * Frame.cell o.tag 2 j := by
  have a := (Stage.casesRate (b:=b) hu).1
  have h := Stage.atZero (o.past j)
  have h3 : (g j).age b = 3 → j ∈ o.z := fun t => o.recent (by simp [group,t])
  have hx : 0 ≤ startRate u b := by unfold startRate; positivity
  by_cases z : j ∈ o.z
  · have e := o.older j z
    have f : (g j).live = false := by cases hh : (g j).live with
      | false => rfl
      | true => have := h.mpr hh; omega
    simp only [Frame.weightAt,Overlay.bin,Overlay.tagAt,z,if_true,Frame.token,f,
      Bool.false_eq_true,if_false,Frame.cell,Stage.price,RingHom.id_apply]
    by_cases hj : j ∈ o.tag <;> simp [hj] <;> split_ifs <;> norm_num
  · have no : j ∉ o.tag := fun t => z (o.member t)
    have n3 : (g j).age b ≠ 3 := fun e => z (h3 e)
    simp only [Frame.weightAt,Overlay.bin,Overlay.tagAt,z,if_false,Frame.token,
      Frame.cell,Stage.price,RingHom.id_apply,no,marks,group,mem_filter,mem_univ,true_and,←h]
    split_ifs <;> first | norm_num;done | omega | linarith | (aesop <;> omega)
theorem monoSelection (hu : Width u) (f : Frame g) :
    f.selection b u o * 2048^(Fintype.card f.Early + Fintype.card f.Late) ≤
      2^(o.count.ty + o.count.tz) := by
  rw [pow_add,pow_add]
  have e := f.weightEq u o (RingHom.id ℚ) 2048 2048
  simp only [RingHom.id_apply] at e
  rw [←e]
  change _ ≤ (2:ℚ)^(marks b 2 g).card * 2^o.tag.card
  rw [←Frame.prodCell,←Frame.prodCell,←prod_mul_distrib]
  apply prod_le_prod
  · intro j _
    unfold Frame.weightAt Frame.token Stage.price startRate
    simp only [RingHom.id_apply]
    split_ifs <;> positivity
  exact fun j _ => monoToken o hu j _
#print axioms monoSelection
end
end Short2755.Primary.RootGame.Alias29.Reentry
