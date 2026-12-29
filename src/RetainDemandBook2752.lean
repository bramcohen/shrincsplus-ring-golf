import RetainDemandPlan2752
import WarmSource2752

namespace RetainDemand2752
open WarmChain2752 (Slot fees)
open WarmAction2752 (Plan)
open WarmBanks2752 (Book common checkFront checkRear valid Check)
open WarmMenuFields2752 (slots)
open WarmRaw2752 (Mode)
set_option autoImplicit false
set_option maxHeartbeats 1400000

def book (D : Nat) (hint : Slot → Plan) : Book :=
  fun s x => ⟨x,choose D s.root (fees s) (hint s),D⟩

def Legal (s : Slot) := (s.j,s.far) ∈ slots ∧ s.root ≤ 512 ∧
  12 ≤ s.mode.pad ∧ s.mode.pad ≤ 194

theorem common_ok {s : Slot} (h : Legal s) (x : Mode) (hx : x.pad = s.mode.pad)
    (D : Nat) (hint : Slot → Plan) : common s x (book D hint s x) = true := by
  simp only [common,book,Bool.and_eq_true,decide_eq_true_eq,hx]
  refine ⟨⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩,?_⟩
  apply List.all_eq_true.mpr
  intro f _
  simp

theorem positive (s : Slot) : ∀ f ∈ fees s, 0 < f.v := by
  intro f hf
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
  change 0 < v
  unfold WarmMenuFields2752.levels at hv
  split at hv
  · simp at hv; omega
  · split at hv <;> simp at hv <;> omega

theorem left_ok {D : Nat} (hd : D ≤ 31) (hint : Slot → Plan) {s : Slot}
    (h : Legal s) (lo : s.j < 8) (x : Mode) (hx : x.pad = s.mode.pad) :
    checkFront D s x (book D hint s x) = true := by
  unfold checkFront
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨common_ok h x hx D hint,lo⟩,?_⟩
  simp only [book,Nat.max_self]
  exact covered hd h.2.1 (positive s) _ _ _

theorem right_ok {D : Nat} (hd : D ≤ 31) (hint : Slot → Plan) {s : Slot}
    (h : Legal s) (hi : 8 ≤ s.j) (x : Mode) (hx : x.pad = s.mode.pad) :
    checkRear D s x (book D hint s x) = true := by
  unfold checkRear
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨common_ok h x hx D hint,hi⟩,?_⟩
  apply List.all_eq_true.mpr
  intro a _
  apply List.all_eq_true.mpr
  intro b _
  simp only [book,Nat.max_self]
  exact covered hd h.2.1 (positive s) _ _ _

theorem list_ok {f : Check} {B : Book} {ss : List Slot}
    (ok : ∀ s ∈ ss, ∀ x : Mode, x.pad = s.mode.pad → f s x (B s x) = true) :
    valid f B ss = true := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [valid,ok s (by simp) s.mode rfl,ok s (by simp) (WarmForward2752.ordinary s.mode) rfl,
      ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))]
    simp

end RetainDemand2752
