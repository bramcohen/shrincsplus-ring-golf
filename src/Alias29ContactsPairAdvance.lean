import Alias29ContactsPairStatus
import Alias29ContactsAdvance
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

def menu (g : Status) (u b : ℕ) : List Run :=
  if g.live then rootRuns else
    Run.dark :: (activeRuns (starts u b) false ++ activeRuns (starts u b) true)

def cost (g : Status) (u b : ℕ) (mark : Bool) (r : Choice) : ℚ :=
  if r.shape=.dark then 1 else g.rate u b r.shape.first * (r.shape.atom 1).copies / 16 * prepaid r.radius mark

theorem costPos (g : Status) (u b : ℕ) (mark : Bool) (r : Choice) : 0 ≤ cost g u b mark r := by
  have := g.ratePos u b r.shape.first
  unfold cost;split <;> positivity


variable {X : Type} {u b : ℕ} {p : X → Path} {key : X → Fin u} {w : Path}
  {S T : Finset X} {M : ℚ} {g : Status} {r : Choice}

theorem idle (old : History p key w S b M g) (sub : T ⊆ S)
    (m : ∀ x ∈ T, Models (p x) w (4*b) .dark) :
    History p key w T (b+1) M g := by
  constructor
  · intro x hx
    obtain ⟨a,z⟩ := current w b (m x hx)
    exact z.trans (a.symm.trans (old.1 x (sub hx)))
  cases g with
  | centered =>
    intro V v _
    have e : V = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact Bool.false_ne_true ((current w b (m x (v hx))).1.mp ((old.1 x (sub (v hx))).mpr rfl))
    simpa [e] using sparseNonneg p (show Sparse p blank S (4*b) M from old.2)
  | pending => exact ⟨sparseMono p old.2.1 sub le_rfl,fun x h => old.2.2 x (sub h)⟩
  | released a i rad mark =>
    obtain ⟨s,l,h,d,k,u⟩ := old.2
    exact ⟨sparseMono p s sub le_rfl,Nat.lt_succ_of_lt l,h,d,
      fun x hx => k x (sub hx),fun x hx y hy => u x (sub hx) y (sub hy)⟩

theorem advance (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ x ∈ S, ((p x).site 0).val < u) (hb : b < 11)
    (old : History p key w S b M g) (sub : T ⊆ S) (ne : T.Nonempty)
    (m : ∀ x ∈ T, Choice.Matches (p x) w (4*b) r) (mark : Bool)
    (ok : Available r.radius (r.shape.finalBit-1) mark) :
    r.shape ∈ menu g u b ∧ History p key w T (b+1) (M*cost g u b mark r) (g.after b r mark) := by
  obtain ⟨x,hx⟩ := ne
  have v := Choice.valid (m x hx)
  have e := (current w b (m x hx).1).1.symm.trans (old.1 x (sub hx))
  rw [←Choice.outset (m x hx)] at e
  by_cases d : r.shape=.dark
  · have f1 : r=.plain .dark := by cases r <;> simp [Choice.shape] at d ⊢;exact d
    subst r
    simp only [Choice.shape] at e
    have f : g.live=false := Bool.eq_false_iff.mpr fun z => Bool.false_ne_true (e.mpr z)
    simp only [Choice.shape,menu,f,Bool.false_eq_true,if_false,List.mem_cons,true_or,cost,if_true,
      Status.after,mul_one,true_and]
    exact idle old sub (fun y hy => (m y hy).1)
  have span := Run.span v d
  suffices h : r.shape ∈ menu g u b ∧ Sparse p blank T (4*b+r.shape.finalBit)
      (M * g.rate u b r.shape.first * (r.shape.atom 1).copies/16) by
    have t := debit p key w T b _ (g:=g) v d ok h.2 m
    rw [cost,if_neg d]
    exact ⟨h.1,by convert t using 1;ring⟩
  by_cases live : g.live=true
  · obtain ⟨mem,_,t⟩ := liveRuns v (e.mpr live)
    rw [menu,if_pos live]
    refine ⟨mem,?_⟩
    cases g <;> try contradiction
    rw [Status.rate,mul_one]
    cases r with
    | plain rr => exact rootTransfer p old.2 sub (by omega) v d t (fun y hy => (m y hy).1)
    | muted => contradiction
  have t := incomingRuns d (mt e.mp live)
  have c := (Choice.need (m x hx) t).1
  have z := priceOrigin (b:=⟨b,hb⟩) (j:=⟨r.shape.first,by omega⟩)
    hu (hp x (sub hx)) hw c (w.site 0)
  have mem := Run.active v t (starts u b) z.1
  constructor
  · rw [menu,if_neg live,List.mem_cons,List.mem_append]
    right
    cases h : decide (2 ≤ r.shape.first) <;> rw [h] at mem
    · exact Or.inl mem
    · exact Or.inr mem
  cases g with
  | centered => contradiction
  | pending =>
    have a := firstTransfer p key (b:=⟨b,hb⟩) hu hw old.2.1 sub old.2.2 ⟨x,hx⟩ t m
    simp only [Status.rate]
    have hu' : 0 < u-1 := by rcases hu with rfl|rfl|rfl <;> decide
    have u' : 0 < ((u-1:ℕ):ℚ) := by exact_mod_cast hu'
    convert a.2 using 1
    field_simp
  | released a i wide tag =>
    obtain ⟨s,l,h,ok',k,j⟩ := old.2
    have a' := backTransfer p ok' s sub h hb l k j ⟨x,hx⟩ t m
    have z' := prepaidPos ok'
    simp only [Status.rate]
    convert a' using 1
    field_simp

#print axioms advance
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
-- probe orig032 1231
