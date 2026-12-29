import RetainDemandBook2752
import RetainShiftFront2752
import RetainShiftRear2752
import RetainWarmRear2752

namespace RetainDemand2752
open WarmChain2752 (Slot)
open WarmAction2752 (Plan)
open WarmSource2752 (pad)
open RetainWarmLink2752 (input)
open RetainShiftPack2752 (roots)
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem root_le (μ q z m k j : Nat) (far : Bool) :
    roots μ q z m k j far ≤ 512 := by
  unfold roots
  split
  · exact Nat.le_trans (Nat.sub_le ..) (WarmCaps2752.start_le ..)
  split
  · exact Nat.le_trans (Nat.sub_le ..) (WarmCaps2752.invoice_le ..)
  · decide

theorem front {q D : Nat} (hq : q ≤ 28) (hd : D ≤ 31)
    (μ z m k : Nat) (big : Bool) (d : Fin 4) (hint : Slot → Plan) :
    RetainShiftPack2752.check μ q z m k big d D (book D hint) = true := by
  apply List.all_eq_true.mpr
  intro far _
  apply list_ok
  intro s hs
  obtain ⟨key,hk,rfl⟩ := List.mem_map.mp hs
  obtain ⟨a,b⟩ := WarmFront2752.key_ok d.isLt far key hk
  have p : 12 ≤ pad (input q z big) 170 ∧ pad (input q z big) 170 ≤ 194 := by
    cases big <;> simp [pad,input] <;> omega
  exact left_ok hd hint ⟨a,root_le ..,p⟩ b

theorem rear {q D : Nat} (hq : q ≤ 28) (hd : D ≤ 31)
    (z m l : Nat) (big : Bool) (hint : Slot → Plan) :
    WarmSource2752.checkRight (input q z big) D (book D hint) m l = true := by
  apply list_ok
  intro s hs
  have p : 12 ≤ pad (input q z big) 104 ∧ pad (input q z big) 104 ≤ 194 := by
    cases big <;> simp [pad,input] <;> omega
  have legal := (WarmRear2752.ready p.2).1 s hs
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
  have hi : 8 ≤ j := by simp at hj; omega
  exact right_ok hd hint ⟨legal.1,WarmSource2752.back_le ..,p⟩ hi

def plans (D q z l : Nat) (hint : Fin 4 → Plan) : RetainShiftPack2752.Plans :=
  fun i _ => choose D (RetainRearFields2752.root q z i.val l)
    (RetainShiftPack2752.fees q i.val) (hint i)

theorem four {D : Nat} (hd : D ≤ 31) (q z m l : Nat) (big : Bool) (hint : Fin 4 → Plan) :
    RetainShiftPack2752.rearCheck q z l m D big
      (plans D q z (RetainShiftPack2752.actual q l m) hint) = true := by
  apply List.all_eq_true.mpr
  intro i _
  have hr : RetainRearFields2752.root q z i.val (RetainShiftPack2752.actual q l m) ≤ 512 :=
    WarmCaps2752.invoice_le ..
  have e := covered hd hr (RetainShiftPack2752.positive q i.val) (hint i)
  exact Bool.and_eq_true_iff.mpr ⟨e _ _,e _ _⟩

end RetainDemand2752
