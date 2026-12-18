import Alias29ContactsStage
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

def menu (g : Stage) (u b : ℕ) : List Run :=
  if g.live then rootRuns else
    Run.dark :: (activeRuns (starts u b) false ++ activeRuns (starts u b) true)

def cost (g : Stage) (u b : ℕ) (mark : Bool) (r : Run) : ℚ :=
  if r=.dark then 1 else g.rate u b r.first * (r.atom (boost mark)).copies / 16

theorem costPos (g : Stage) (u b : ℕ) (mark : Bool) (r : Run) : 0 ≤ cost g u b mark r := by
  have := g.ratePos u b r.first
  unfold cost;split <;> positivity

theorem liveRuns {r : Run} (v : r.valid) (e : (r.atSlot 0).central=true) :
    r ∈ rootRuns ∧ r ≠ .dark ∧ r.toll=0 := by
  cases r <;> simp only [Run.valid,Run.atSlot] at *
    <;> (try split_ifs at e) <;> simp [Event.central,Run.toll,rootRuns,streaks] at * <;> omega

theorem incomingRuns {r : Run} (d : r ≠ .dark) (e : (r.atSlot 0).central ≠ true) :
    r.toll=1 := by
  cases r <;> simp only [Run.toll,Run.atSlot] at *
    <;> (try split_ifs at e) <;> simp_all [Event.central] <;> omega

variable {X : Type} {u b : ℕ} {p : X → Path} {key : X → Fin u} {w : Path}
  {S T : Finset X} {M : ℚ} {g : Stage} {r : Run}

theorem advance (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ x ∈ S, ((p x).site 0).val < u) (hb : b < 11)
    (old : History p key w S b M g) (sub : T ⊆ S) (ne : T.Nonempty)
    (m : ∀ x ∈ T, Models (p x) w (4*b) r) (mark : Bool) :
    r ∈ menu g u b ∧ History p key w T (b+1) (M*cost g u b mark r) (g.after b r mark) := by
  obtain ⟨x,hx⟩ := ne
  have v := (m x hx).1
  have e := (current w b (m x hx)).1.symm.trans (old.1 x (sub hx))
  by_cases d : r=.dark
  · subst r
    have f : g.live=false := Bool.eq_false_iff.mpr fun z => Bool.false_ne_true (e.mpr z)
    simp only [menu,f,Bool.false_eq_true,if_false,List.mem_cons,true_or,cost,if_true,
      Stage.after,mul_one,true_and]
    exact darkStep p key w S b M old sub m
  have span := Run.span v d
  suffices h : r ∈ menu g u b ∧ Sparse p blank T (4*b+r.finalBit)
      (M * g.rate u b r.first * (r.atom 1).copies/16) by
    have t := chargeStep p key w T b _ (g:=g) mark v d h.2 m
    rw [cost,if_neg d,boostEq,Nat.cast_mul]
    exact ⟨h.1,by convert t using 1;ring⟩
  by_cases live : g.live=true
  · obtain ⟨mem,_,t⟩ := liveRuns v (e.mpr live)
    rw [menu,if_pos live]
    refine ⟨mem,?_⟩
    cases g <;> try contradiction
    rw [Stage.rate,mul_one]
    exact rootTransfer p old.2 sub (by omega) v d t m
  have t := incomingRuns d (mt e.mp live)
  have c := (contact (m x hx) t).1
  have z := priceOrigin (unitTape (p x)) w (b:=⟨b,hb⟩) (j:=⟨r.first,by omega⟩)
    hu (hp x (sub hx)) hw c (w.site 0)
  have mem := Run.active v t (starts u b) z.1
  constructor
  · rw [menu,if_neg live,List.mem_cons,List.mem_append]
    right
    cases h : decide (2 ≤ r.first) <;> rw [h] at mem
    · exact Or.inl mem
    · exact Or.inr mem
  cases g with
  | centered => contradiction
  | pending =>
    have a := firstTransfer p key (b:=⟨b,hb⟩) hu hw old.2.1 sub old.2.2 ⟨x,hx⟩ t m
    simp only [Stage.rate]
    have hu' : 0 < u-1 := by rcases hu with rfl|rfl|rfl <;> decide
    have u' : 0 < ((u-1:ℕ):ℚ) := by exact_mod_cast hu'
    convert a.2 using 1
    field_simp
  | released a i wide tag =>
    have k := old.2.2.2.2
    have a' := backTransfer p tag old.2.1 sub old.2.2.2.1 hb old.2.2.1 k
      (fun z hz y hy => sameSite w (k z hz) (k y hy)) ⟨x,hx⟩ t m
    have z' : 0 < (credit wide tag:ℚ) := Nat.cast_pos.mpr (charged ..)
    simp only [Stage.rate]
    convert a' using 1
    field_simp

#print axioms advance
end Short2755.Primary.RootGame.Alias29.Reentry
