import Uniform2752InteriorBandFlag

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Positive
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
set_option autoImplicit false
noncomputable section


def pair (p : ℚ × ℚ) := 0 ≤ p.1 ∧ 0 ≤ p.2
def vec (v : QVec) := ∀ c, pair (qat v c)
def flags (V : QFlags) := ∀ p ∈ V, vec p.2
def pending (Z : QChanges) := ∀ p ∈ Z, flags p.2

theorem empty : vec [] := by simp [vec,pair,qat,List.getD]

theorem lookup {V : QFlags} (ok : flags V) (f : ℕ) {v : QVec} (base : vec v) :
    vec ((qlookup V f).getD v) := by
  rw [qlookup]
  cases e : V.find? (fun p => p.1 == f) with
  | none => exact base
  | some p => exact ok p (List.mem_of_find?_eq_some e)

theorem kids {V : QFlags} (ok : flags V) (f : ℕ) :
    vec (children V f).1 ∧ vec (children V f).2 :=
  ⟨lookup ok _ empty,lookup ok _ (lookup ok _ empty)⟩

theorem sum {x y : ℚ × ℚ} (a : pair x) (b : pair y) : pair (addPair x y) :=
  ⟨add_nonneg a.1 b.1,add_nonneg a.2 b.2⟩

theorem row {L R : QVec} (l : vec L) (r : vec R) (es : List Entry) : pair (qadvRow L R es) := by
  induction es with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons e es ih =>
    rw [adv_cons]
    apply sum _ ih
    obtain ⟨a,b⟩ := l e.h
    obtain ⟨c,d⟩ := r e.h
    simp only [pair,contribution]
    constructor <;> positivity

theorem advance {V : QFlags} (ok : flags V) (op : Op) (f : ℕ) : vec (qadvance op V f) := by
  intro c
  rw [advance_at]
  exact row (kids ok f).1 (kids ok f).2 _

theorem scale {v : QVec} (ok : vec v) (den : ℕ) : vec (qscale den v) := by
  intro c
  constructor
  · change 0 ≤ component false (qat (qscale den v) c)
    rw [scale_at]
    exact div_nonneg (ok c).1 (Nat.cast_nonneg _)
  change 0 ≤ component true (qat (qscale den v) c)
  rw [scale_at]
  exact div_nonneg (ok c).2 (Nat.cast_nonneg _)

theorem mix {ds : QFlags} (ok : flags ds) (c : ℕ) (m : List ℕ) :
    pair (qmixRow ds c m) := by
  induction ds with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons d ds ih =>
    rw [mix_cons]
    have h := ok d (by simp) c
    exact sum ⟨mul_nonneg h.1 (Nat.cast_nonneg _),mul_nonneg h.2 (Nat.cast_nonneg _)⟩
      (ih fun p hp => ok p (List.mem_cons_of_mem _ hp))

theorem table {ds : QFlags} (ok : flags ds) (rows : List (List ℕ)) :
    vec (rows.zipIdx.map fun p => qmixRow ds p.2 p.1) := by
  intro c
  rw [qat,List.getD,List.getElem?_map]
  cases e : rows.zipIdx[c]? with
  | none => exact ⟨le_rfl,le_rfl⟩
  | some v => exact mix ok v.2 v.1

theorem extras {V : QFlags} {Z : QChanges} (a : flags V) (b : pending Z) (fi : FlagIn) :
    flags ((Z.map fun dz => (dz.1,qadvance fi.plain dz.2 fi.f)) ++
      fi.locals.map fun dop => (dop.1,qadvance dop.2 V fi.f)) := by
  intro p hp
  rcases List.mem_append.mp hp with old|new
  · obtain ⟨dz,h,rfl⟩ := List.mem_map.mp old
    exact advance (b dz h) _ _
  obtain ⟨dop,_,rfl⟩ := List.mem_map.mp new
  exact advance a _ _

theorem flag {V : QFlags} {Z : QChanges} (a : flags V) (b : pending Z)
    (den front : ℕ) (first : Bool) (fi : FlagIn) :
    vec (qflagStep den front V Z first fi).1 ∧ flags (qflagStep den front V Z first fi).2 := by
  have ex := extras a b fi
  have plain := advance a fi.plain fi.f
  cases first <;> simp only [qflagStep,Bool.false_eq_true,if_false,if_true]
  · refine ⟨scale plain _,?_⟩
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact scale (ex x hx) _
  refine ⟨scale (table ?_ _) _,fun p hp => by simp at hp⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|h
  · exact plain
  exact ex p h

theorem push {V : QFlags} {v : QVec} (h : flags V) (p : vec v) (f : ℕ) :
    flags (V ++ [(f,v)]) := by
  intro x hx
  rcases List.mem_append.mp hx with m|m
  · exact h _ m
  obtain rfl := List.mem_singleton.mp m
  exact p

theorem add {Z : QChanges} (z : pending Z) {v : QVec} (p : vec v) (d f : ℕ) :
    pending (qaddChange Z d f v) := by
  rw [qaddChange]
  split
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    split
    · exact push (z _ hy) p f
    exact z _ hy
  intro x hx
  rcases List.mem_append.mp hx with m|m
  · exact z _ m
  obtain rfl := List.mem_singleton.mp m
  exact push (V := []) (by simp [flags]) p f

def state (st : QFlags × QChanges) := flags st.1 ∧ pending st.2

theorem block (den front : ℕ) {st : QFlags × QChanges} (ok : state st) (B : BlockIn) :
    state (qblockStep den front st B) := by
  unfold qblockStep
  refine List.foldlRecOn (motive := state) _ _ (by simp [state,flags,pending]) ?_
  intro acc h fi _
  obtain ⟨plain,extras⟩ := flag ok.1 ok.2 den front B.first fi
  refine ⟨push h.1 plain fi.f,?_⟩
  exact List.foldlRecOn (motive := pending) _ _ h.2
    fun _ z x hx => add z (extras x hx) x.1 fi.f

theorem start (v : Vec) : vec (qvec v) := by
  intro c
  rw [qvec,qat,List.getD,List.getElem?_map]
  cases v[c]? with
  | none => exact ⟨le_rfl,le_rfl⟩
  | some p => exact ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩

theorem blocks (den front : ℕ) (bs : List BlockIn) (T0 T4 : Vec) :
    state (bs.foldl (qblockStep den front) ([(0,qvec T0),(4,qvec T4)],[])) := by
  refine List.foldlRecOn (motive := state) _ _ ?_ (fun _ h B _ => block den front h B)
  refine ⟨?_,by simp [pending]⟩
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact start _
  exact start _

end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Positive
