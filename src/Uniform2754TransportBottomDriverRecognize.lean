import Uniform2754TransportBottomDriverPublic
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

variable {K S : Type} (w : Layout K) (a : K → Accepted) (u : Setup K S)
    (released : K × Coord → Bool) (x : K × Coord → Label)

/-- Restore only the available entries. The arbitrary value at an absent
entry is never consulted by a recognizable request. -/
def restored (v : K × Coord → Option Label) : K × Coord → Label :=
  fun j => (v j).getD (0,0)

theorem visible_operand (f : Field) (i : Half) (hm : w.missing a u released f i = none) :
    w.operand a u (restored (PublicRun.visible x released)) f i = w.operand a u x f i := by
  change unavailable a released i (w.fields a u.fallback f) = none at hm
  change value _ (w.fields a u.fallback f) i = value _ (w.fields a u.fallback f) i
  generalize w.fields a u.fallback f = src at hm ⊢
  cases src with
  | fixed => rfl
  | marked j slot =>
    by_cases e : (slot i).val = (marks a j).a.selected
    · have h : released j = true := by
        cases hr : released j with
        | true => rfl
        | false => simp [unavailable,hr,e] at hm
      simp [value,unary,Site.rename,e,restored,PublicRun.visible,h]
    · simp [value,unary,Site.rename,e]

def middle : Output K → Prop
  | .nonce .. => False
  | _ => True

theorem visible_key (o : Output K) (mid : middle o)
    (hm : w.firstMissing a u released (w.read o) = none) :
    (w.build a u).keys (restored (PublicRun.visible x released)) (w.read o) =
      (w.build a u).keys x (w.read o) := by
  change packet _ (w.operand a u (restored (PublicRun.visible x released))) _ =
    packet _ (w.operand a u x) _
  cases o with
  | nonce => contradiction
  | q k b c d i =>
    simp only [read,packet]
    rw [visible_operand w a u released x _ _ hm]
  | h k b d p =>
    simp only [read,packet]
    rw [visible_operand w a u released x _ _ hm]
  | pair k b p =>
    simp only [read,firstMissing] at hm
    have clear {A : Type} {l r : Option A} (e : l.or r = none) :
        l = none ∧ r = none := by cases l <;> simp_all
    obtain ⟨l,r⟩ := clear hm
    simp only [read,packet]
    rw [visible_operand w a u released x _ _ l,visible_operand w a u released x _ _ r]

def Recognized (v : K × Coord → Option Label) (n : ℕ) (o : Output K) : Prop :=
  examined a o ∧ middle o ∧ w.firstMissing a u released (w.read o) = none ∧
  (w.build a u).keys (restored v) (w.read o) = n

theorem recognized_iff (n : ℕ) (o : Output K) :
    w.Recognized a u released (PublicRun.visible x released) n o ↔
      examined a o ∧ middle o ∧ w.firstMissing a u released (w.read o) = none ∧
      (w.build a u).keys x (w.read o) = n := by
  unfold Recognized
  refine and_congr_right fun _ => and_congr_right fun mid => and_congr_right fun hm => ?_
  rw [visible_key w a u released x o mid hm]

variable [Fintype K] [DecidableEq K]

theorem recognized_unique (hx : x ∈ box (w.build a u).excluded) (n : ℕ) (o p : Output K)
    (ho : w.Recognized a u released (PublicRun.visible x released) n o)
    (hp : w.Recognized a u released (PublicRun.visible x released) n p) : o = p := by
  rw [recognized_iff] at ho hp
  exact w.no_alias u (((w.build a u).clean x).mpr hx) ho.1 hp.1
    (ho.2.2.2.trans hp.2.2.2.symm)

theorem recognize_or_hit (hx : x ∈ box (w.build a u).excluded) (d : K × Coord)
    (act : Action (K × Coord)) (o : Output K) (ho : examined a o) (mid : middle o)
    (eq : (act.view x).2 = (w.build a u).keys x (w.read o)) :
    w.Recognized a u (act.view x).1 (PublicRun.visible x (act.view x).1) (act.view x).2 o ∨
    Probe.hit (Action.query w (w.build a u).excluded d act) x := by
  cases hm : w.firstMissing a u (act.view x).1 (w.read o) with
  | none =>
    left
    rw [recognized_iff]
    exact ⟨ho,mid,hm,eq.symm⟩
  | some j =>
    right
    exact Action.clash_hit w d act a u x hx ⟨o,ho,eq,by rw [hm]; rfl⟩

#print axioms recognized_unique
#print axioms recognize_or_hit
end
end Uniform2754.Menu.Transport.QueueSite.Layout
