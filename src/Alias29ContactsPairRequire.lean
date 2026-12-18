import Alias29ContactsPairFinal
import Alias29ContactsDrawAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7800

variable {H : Type}
abbrev Ranks (H : Type) := Strip H × Vector11
abbrev Row (H : Type) (i : Fin 11) := (H → Fin (radix i.val)) × Fin (radix i.val)

def put (i : Fin 11) (z : Row H i) (r : Ranks H) : Ranks H :=
  (Function.update r.1 i z.1,Function.update r.2 i z.2)

def swapBoth (i : Fin 11) : Row H i × Ranks H ≃ Row H i × Ranks H where
  toFun x := ((x.2.1 i,x.2.2 i),put i x.1 x.2)
  invFun x := ((x.2.1 i,x.2.2 i),put i x.1 x.2)
  left_inv x := by simp [put]
  right_inv x := by simp [put]

variable [Fintype H] [DecidableEq H]
theorem expand (i : Fin 11) (f : Ranks H → ℚ) :
    avg f = avg (fun z : Row H i => avg (fun r => f (put i z r))) := by
  let : Nonempty (Fin (radix i.val)) := ⟨⟨0,(Paths.limits i.val).1⟩⟩
  have e := avgCongr (swapBoth (H:=H) i) (fun x => f x.2)
  rw [avgProd (A:=Row H i) (B:=Ranks H),avgProd (A:=Row H i) (B:=Ranks H)] at e
  change avg (fun _ : Row H i => avg f) = _ at e
  rw [avgConst] at e
  exact e

def supply (w : Path) (a : H → Path) (t : ℕ) :=
  ∀ o, ∃ j, (a j).site t = pairSite (w.site t) (w.dir (t-1)) o

def covered (w : Path) (a : H → Path) (r : Ranks H) (t : ℕ) :=
  Direct (paths a) w (stripDigits r.1) (Paths.ordinary r.2) t

def Need (w : Path) (a : H → Path) (r : Ranks H) (b : ℕ) (incoming seen : Bool) :=
  (incoming=true → 0<4*b ∧ supply w a (4*b)) ∧
  (∀ t, 4*b ≤ t → t<44 → covered w a r t ∨ supply w a (t+1)) ∧
  (seen=true ∨ ∃ t, 4*b ≤ t ∧ t<44 ∧ ¬ covered w a r t)

variable (w : Path) (a : H → Path) (i : Fin 11) (z : Row H i) (r : Ranks H)

theorem unchanged (t : ℕ) (lo : 4*(i.val+1) ≤ t) (hi : t<44) :
    covered w a (put i z r) t ↔ covered w a r t := by
  let j : Fin 11 := ⟨t/4,by omega⟩
  have k : j≠i := by intro e;have v := congrArg Fin.val e;unfold j at v;simp at v;omega
  simp only [covered,put,Direct,GoodSend,stripDigits,ordinaryAt _ _ j (show t/4=j.val from rfl),
    Function.update_of_ne k]

theorem needAfter (incoming seen : Bool) :
    Need w a (put i z r) (i.val+1) incoming seen ↔ Need w a r (i.val+1) incoming seen := by
  unfold Need
  refine and_congr_right fun _ => and_congr ?_ (or_congr Iff.rfl ?_)
  · exact forall_congr' fun t => forall_congr' fun l => forall_congr' fun h =>
      or_congr (unchanged w a i z r t l h) Iff.rfl
  exact exists_congr fun t => and_congr_right fun l => and_congr_right fun h =>
    not_congr (unchanged w a i z r t l h)

theorem chooseMask {incoming seen : Bool} (h : Need w a (put i z r) i.val incoming seen) :
    ∃ d : Mask, Duties w (4*i.val) (needMask incoming d) a ∧
      digitMask a w i.val d z.1 z.2 ∧ Need w a r (i.val+1) (pending d) (paid seen d) := by
  let q := put i z r
  let d := univ.filter (fun j : Fin 4 => ¬covered w a q (4*i.val+j.val))
  have e (j : Fin 4) : j∈d ↔ ¬covered w a q (4*i.val+j.val) := by simp [d]
  refine ⟨d,?_,?_,(needAfter w a i z r _ _).mp ?_⟩
  · intro j hj
    have v := (mem_filter.mp hj).2
    split at v
    · rename_i eq;rw [eq,Nat.add_zero];exact h.1 v
    · rename_i ne
      have y := h.2.1 (4*i.val+(j.val-1)) (by omega) (by omega)
      have t := y.resolve_left ((e _).mp v)
      rw [show 4*i.val+(j.val-1)+1=4*i.val+j.val by omega] at t
      exact ⟨by omega,t⟩
  · have y : ∀ j : Fin 4, covered w a q (4*i.val+j.val) ↔ j∉d := by
      intro j;rw [e];simp
    have t := (stripMask a w d i q.1 q.2).mp y
    simpa only [q,put,Function.update_self] using t
  refine ⟨?_,fun t l b => h.2.1 t (by omega) b,?_⟩
  · intro v
    have t := (h.2.1 (4*i.val+3) (by omega) (by omega)).resolve_left
      ((e 3).mp (of_decide_eq_true v))
    rw [show 4*i.val+3+1=4*(i.val+1) by omega] at t
    exact ⟨by omega,t⟩
  rcases h.2.2 with f|⟨t,l,b,n⟩
  · exact Or.inl (by simp [paid,f])
  by_cases u : 4*(i.val+1)≤t
  · exact Or.inr ⟨t,u,b,n⟩
  have o : d.Nonempty := ⟨⟨t-4*i.val,by omega⟩,(e _).mpr
    (by simp only [Nat.add_sub_of_le l];exact n)⟩
  exact Or.inl (by simp [paid,o])

#print axioms expand
#print axioms chooseMask
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
