import Alias29ContactsBackward
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 9000

variable {H : Type} [Fintype H] (p : H → Path) (w : Path)
theorem livePhysical (i : ℕ) :
    (paths p).count (w.cursor i) ≠ 0 ↔ liveAt p w i := by
  simp [Tapes.count,paths,Path.cursor,liveAt]
  constructor
  · rintro ⟨x,e⟩;exact ⟨x,by by_contra f;simp [f] at e⟩
  · rintro ⟨x,e⟩;exact ⟨x,by simp [e]⟩

theorem activePhysical {n : ℕ} (i : ℕ) (f : Fin n → Bool)
    (agrees : ∀ j : Fin n, f j = w.dir (i+j.val)) :
    Alias29.active (paths p).count Alias29.advance n (w.cursor i) f ↔
      ∀ t, i ≤ t → t ≤ i+n → liveAt p w t := by
  induction n generalizing i with
  | zero =>
    rw [Alias29.active,livePhysical]
    exact ⟨fun h t a b => by rwa [show t=i by omega],fun h => h _ le_rfl le_rfl⟩
  | succ n ih =>
    rw [Alias29.active,livePhysical,agrees 0]
    have a : Alias29.advance (w.cursor i) (w.dir (i+(0:Fin (n+1)).val)) = w.cursor (i+1) := by
      simp [w.next]
    rw [a,ih (i+1) _ (by intro j;rw [agrees];congr 1;simp;omega)]
    constructor
    · rintro ⟨a,b⟩ t l h
      rcases l.eq_or_lt with e|e
      · rwa [←e]
      exact b _ e (by omega)
    exact fun h => ⟨h _ le_rfl (by omega),fun t l u => h t (by omega) (by omega)⟩

theorem finalPhysical {n : ℕ} (i : ℕ) (f : Fin n → Bool)
    (agrees : ∀ j : Fin n, f j = w.dir (i+j.val)) :
    stop Alias29.advance n (w.cursor i) f = w.cursor (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [stop,agrees 0]
    have a : Alias29.advance (w.cursor i) (w.dir (i+(0:Fin (n+1)).val)) = w.cursor (i+1) := by
      simp [w.next]
    rw [a,ih (i+1) _ (by intro j;rw [agrees];congr 1;simp;omega)]
    congr 1;omega

variable (v : Word44)
theorem fullEq : full (paths p) v ↔ fullFrom p (fromRoute v) 0 := by
  let a := fromRoute v
  have h := activePhysical p a 0 (n:=44) (fun j => a.dir j.val) (by simp)
  change full (paths p) (a.route 44) ↔ _ at h
  rw [show a.route 44=v by exact fromEq _] at h
  exact h

theorem finalEq :
    finalCount (paths p) v = (paths p).count ((fromRoute v).cursor 44) := by
  let a := fromRoute v
  have h := finalPhysical a 0 (n:=44) (fun j => a.dir j.val) (by simp)
  have z := congrArg (paths p).count h
  change finalCount (paths p) (a.route 44) = _ at z
  rw [show a.route 44=v by exact fromEq _] at z
  exact z

def stripDigits (y : Strip H) (j : H) := Paths.ordinary (fun i => y i j)
theorem framesEq (y : Strip H) :
    future p v 0 y = frames (paths p) (stripDigits y) (fun _ _ => false) v := by
  rw [future,frames,Nat.sub_zero,List.range_eq_range']
  apply List.map_congr_left
  intro b h
  rw [←List.range_eq_range'] at h
  have l := mem_range.mp h
  rw [column,dif_pos l,directionFrame,fromEq]
  have t : targets (paths p) (fun j => digitAt b (y ⟨b,l⟩ j)) v b =
      targets (paths p) (stripDigits y) v b := by
    unfold targets
    apply filter_congr
    intro z _
    apply forall_congr'
    intro i
    simp only [Direct,GoodSend,stripDigits,ordinaryAt _ _ ⟨b,l⟩
      (show (4*b+i.val)/4=b by omega)]
  simp only [frame,t]

variable {I : Type} [Fintype I] {μ : RateAudit.Law I} (a : GuardData μ (paths p))
  (x : Word44 → ℚ) (hx : ∀ j, 0 ≤ x j)
theorem prefixEq (y : Strip H) :
    (localPrefix (paths p) (stripDigits y) (fun _ _ => false) a x hx).bound v =
      score p v (a.m v) (coeff (paths p) a v) (x v) 0 16 y := by
  simp only [Prefix.bound,localPrefix,score,fullEq,framesEq]
  split
  · simp [Lanes.pay,Lanes.factor]
  · simp [Lanes.pay,mul_comm]

#print axioms prefixEq
#print axioms finalEq
end
end Short2755.Primary.RootGame.Alias29.Reentry
