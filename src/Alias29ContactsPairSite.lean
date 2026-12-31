import Alias29ContactsRun
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 550000
set_option maxRecDepth 6000

/-- Boolean role identifies the outer of the two ordered assignments.
The direction d is the incoming target bit at the activation layer. -/
def pairSite (y : Site) (d outer : Bool) : Site :=
  ⟨(y.val + (if outer then (if d then 1023 else 1026) else (if d then 1024 else 1025))) % 2049,
   Nat.mod_lt _ (by decide)⟩

theorem innerSource (y : Site) (d : Bool) : pairSite y d false = source y (!d) := by
  apply Fin.ext;cases d <;> simp [pairSite,source] <;> omega

theorem siteFar {a w : Path} {t : ℕ} {d outer : Bool}
    (p : a.site t = pairSite (w.site t) d outer) : Far (unitTape a) w t () := by
  change alt _ _ (((a.site t).val:ℤ) - _)
  rw [p]
  refine ⟨if outer then (if d then -1 else 2) else (if d then 0 else 1),?_,?_,?_⟩
  all_goals cases outer <;> cases d <;> simp [Geometry.same,pairSite] <;> omega

theorem prescribedSite {H : Type} {p : Tapes H} {w : Path} {t : ℕ} {h : H}
    (ne : p.pos h (t+1) ≠ Sibling w t) (o : Bool)
    (e : Pair (p.pos h (t+1)) (step (Sibling w t) (if o then !(w.dir t) else w.dir t))) :
    p.pos h (t+1) = pairSite (w.site (t+1)) (w.dir t) o := by
  have f := alternativePair p w ne e
  have l := (p.pos h (t+1)).isLt
  apply Fin.ext
  rw [w.follows]
  cases o <;> cases k : w.dir t <;> simp [Sibling,k,step,Geometry.same,pairSite] at f ⊢ <;> omega

theorem pairAssignments {H : Type} {p : Tapes H} {w : Path} {t : ℕ}
    {u : H → ℕ → ℕ} {v : ℕ → ℕ} (fail : ¬ Direct p w u v t) (ok : Immediate p w t) :
    ∃ f : Bool → H, Function.Injective f ∧
      ∀ o, p.pos (f o) (t+1) = pairSite (w.site (t+1)) (w.dir t) o := by
  obtain ⟨i,j,n,_,_,a,b⟩ := immediateLabels p w fail ok
  refine ⟨fun o => if o then j else i,?_,?_⟩
  · intro x y;cases x <;> cases y <;> simp [n,Ne.symm n]
  intro o
  apply prescribedSite (fun h => fail (Or.inl ⟨_,h⟩))
  cases o
  · exact a
  · exact b

def innerEvent (change choose : Bool) : Event :=
  if change then (if choose then .enter else .silent)
  else (if choose then .visit else .send)

theorem outerSilent (y : Site) (d b c : Bool) :
    emit (pairSite y d true) b y c = .silent := by
  have n : pairSite y d true ≠ y := by
    intro e;have h := congrArg Fin.val e;have := y.isLt
    cases d <;> simp [pairSite] at h <;> omega
  have h (x z : Bool) : step (pairSite y d true) x ≠ step y z := by
    intro j
    have k := aliasNeeded n j
    cases d <;> simp [AliasSite,pairSite,Geometry.same] at k <;> omega
  simp [emit,n,h]

theorem innerChoice (y : Site) (d b c : Bool) :
    emit (pairSite y d false) b y c = innerEvent (d != c) (b == d) := by
  have n : pairSite y d false ≠ y := by
    intro e;have h := congrArg Fin.val e;have := y.isLt
    cases d <;> simp [pairSite] at h <;> omega
  have h (x z : Bool) : step (pairSite y d false) x = step y z ↔ x=d ∧ z=(!d) := by
    constructor
    · intro e;obtain ⟨u,v⟩ := requiredSource n e
      cases d <;> cases z <;> simp [source,pairSite,Fin.ext_iff] at u v ⊢ <;> omega
    · rintro ⟨rfl,rfl⟩;apply Fin.ext
      cases x <;> simp [pairSite,step] <;> omega
  cases d <;> cases b <;> cases c <;> simp [emit,n,h,innerEvent]

#print axioms innerChoice
#print axioms pairAssignments
end Short2755.Primary.RootGame.Alias29.Reentry
-- probe orig032 1231
