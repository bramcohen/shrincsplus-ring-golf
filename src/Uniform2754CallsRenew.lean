import Uniform2754CallsSigner

/-! Deferred sampling by suffix. The owner searches share one packet
table. A failed attempt fixes a prefix of the three upper search tapes.
The other coordinates may be integrated again at the next frame. -/
namespace Uniform2754.Calls.Fixed
open Alias29 (S1 S2 S3)
open Alias29.U2754.Digest (Answer Place X)
open Digest (Failure Stage mode pick width blocked used)
open Hypertree (Tape Path State Instructions VisitData Program Policy)
open Wire (Table Packet physical searchAt Unread)
open Retry (Frame Attempt)
open Sharp (U)
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 87500
set_option synthInstance.maxSize 20480
set_option maxRecDepth 5000

def blend {K V : Type} (d : K → Prop) (z x : K → V) : K → V :=
  fun k => if d k then z k else x k

section
variable {K V : Type} [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]

theorem blend_law (d : K → Prop) :
    Fair (fun p : (K → V) × (K → V) => blend d p.1 p.2) := by
  intro F
  rw [ex_prod,expect_comm]
  exact (Wire.resample d F).symm

theorem eval_law (k : K) : Fair (fun x : K → V => x k) := by
  classical
  let e : Unit ↪ K := ⟨fun _ => k,fun _ _ _ => Subsingleton.elim _ _⟩
  let u : (Unit → V) ≃ V := ⟨fun f => f (),fun v _ => v,
    fun f => by funext a; cases a; rfl,fun _ => rfl⟩
  exact (Fair.restrict (V:=V) e).comp (Fair.equiv u)

end

abbrev Forest := (S1 X → Hypertree.Tape 0) × (S2 X → Hypertree.Tape 1) × (S3 → Hypertree.Tape 2)
abbrev World := Table × Forest
abbrev Layout := Place ↪ Wire.Place
variable (addr : Layout) (fs : List Failure)

def cell (s : Place) (k : Packet) := searchAt (width s) (addr s) (physical k)

def known (k : Packet) : Prop :=
  (¬ ∃ s, cell addr s k) ∨ ∃ f ∈ fs, cell addr f.place k

def lower (p : S1 X) := ∃ f ∈ fs, p = f.place.2
def middle (p : S2 X) := ∃ f ∈ fs, (f.stage = .second ∨ f.stage = .third) ∧ p = f.place.2.2
def high (p : S3) := ∃ f ∈ fs, f.stage = .third ∧ p = f.place.2.2.2

def forest (z x : Forest) : Forest :=
  (blend (lower fs) z.1 x.1,blend (middle fs) z.2.1 x.2.1,blend (high fs) z.2.2 x.2.2)

def mix (z x : World) : World :=
  (blend (known addr fs) z.1 x.1,forest fs z.2 x.2)

section
variable {I J K L A B C D : Type}
  [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]

private theorem four (p : I → Prop) (q : J → Prop) (r : K → Prop) (t : L → Prop) :
    Fair (fun x : ((I → A) × (J → B) × (K → C) × (L → D)) ×
        ((I → A) × (J → B) × (K → C) × (L → D)) =>
      (blend p x.1.1 x.2.1,blend q x.1.2.1 x.2.2.1,
        blend r x.1.2.2.1 x.2.2.2.1,blend t x.1.2.2.2 x.2.2.2.2)) :=
  (blend_law (V:=A) p).cross ((blend_law (V:=B) q).cross
    ((blend_law (V:=C) r).cross (blend_law (V:=D) t)))

private theorem triple (i : I) (j : J) (k : K) :
    Fair (fun x : (I → A) × (J → B) × (K → C) => (x.1 i,x.2.1 j,x.2.2 k)) :=
  (eval_law (V:=A) i).prod ((eval_law (V:=B) j).prod (eval_law (V:=C) k))
end

theorem mix_law : Fair (fun p : World × World => mix addr fs p.1 p.2) :=
  Fair.reindex (four (A:=Alias29.Shortage.Ans) (B:=Hypertree.Tape 0)
    (C:=Hypertree.Tape 1) (D:=Hypertree.Tape 2)
    (known addr fs) (lower fs) (middle fs) (high fs))

theorem path_law (s : Place) :
    Fair (fun x : Forest => ((x.1 s.2,x.2.1 s.2.2,x.2.2 s.2.2.2) : Path)) :=
  Fair.reindex (triple (A:=Hypertree.Tape 0) (B:=Hypertree.Tape 1)
    (C:=Hypertree.Tape 2) s.2 s.2.2 s.2.2.2)

def path (s : Place) (x : Forest) : Path := (x.1 s.2,x.2.1 s.2.2,x.2.2 s.2.2.2)

theorem eligible {s : Place} (h : ¬ blocked fs s) :
    ¬ middle fs s.2.2 ∧ ¬ high fs s.2.2.2 := by
  constructor
  · rintro ⟨f,hf,e|e,r⟩
    · exact (Digest.eligible h hf).1 e r
    · exact (Digest.eligible h hf).2 e (congrArg Prod.snd r)
  · rintro ⟨f,hf,e,r⟩
    exact (Digest.eligible h hf).2 e r

theorem accessible {s : Place} (h : ¬ used fs s) {k : Packet} (hk : cell addr s k) :
    ¬ known addr fs k := by
  rintro (g|⟨f,hf,e⟩)
  · exact g ⟨s,hk⟩
  exact Wire.fresh_positions (addr.injective.ne (Digest.clean h hf).2) _ hk e

/-- The mask can grow after a failure, including when the new failure
extends a reused suffix. -/
theorem nested (f : Failure) (z x y : World) :
    mix addr (fs ++ [f]) (mix addr fs z x) y =
      mix addr fs z (mix addr (fs ++ [f]) x y) := by
  have grow {K V : Type} (p q : K → Prop) (hp : ∀ k, p k → q k)
      (a b c : K → V) : blend q (blend p a b) c = blend p a (blend q b c) := by
    funext k
    by_cases g : p k
    · simp [blend,g,hp k g]
    · simp [blend,g]
  refine Prod.ext (grow (known addr fs) (known addr (fs ++ [f])) ?_ _ _ _)
    (Prod.ext (grow (lower fs) (lower (fs ++ [f])) ?_ _ _ _)
      (Prod.ext (grow (middle fs) (middle (fs ++ [f])) ?_ _ _ _)
        (grow (high fs) (high (fs ++ [f])) ?_ _ _ _)))
  · rintro k (h|⟨b,hb,h⟩)
    · exact Or.inl h
    exact Or.inr ⟨b,List.mem_append_left _ hb,h⟩
  all_goals rintro k ⟨b,hb,h⟩; exact ⟨b,List.mem_append_left _ hb,h⟩

theorem renew (f : Failure) (z : World) (F : World → ℝ) :
    (𝔼 x, F (mix addr fs z x)) =
      𝔼 x, 𝔼 y, F (mix addr (fs ++ [f]) (mix addr fs z x) y) := by
  simp only [nested]
  refine (mix_law addr (fs ++ [f]) (fun b => F (mix addr fs z b))).symm.trans ?_
  rw [ex_prod]

#print axioms renew
#print axioms path_law
end
end Uniform2754.Calls.Fixed


/-! Compare a read from a fixed world to the conditional one-frame
experiment. All visits, including repeats, execute the stopped search
on the same packet table. Entries for future positions are masked. -/
namespace Uniform2754.Calls.Fixed
open Alias29 (S1 S2 S3)
open Alias29.U2754.Digest (Answer Place X)
open Digest (Failure Stage mode pick width blocked used)
open Hypertree (Tape Path State Instructions VisitData Program Policy)
open Wire (Table Packet physical searchAt Unread)
open Retry (Frame Attempt)
open Sharp (U)
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 87500
set_option synthInstance.maxSize 20480
set_option maxRecDepth 5000

variable (addr : Layout) (fs : List Failure) (s : Place)

def view (t : Table) : Table := fun k =>
  if known addr fs k ∨ cell addr s k then t k else 0

def project (z : World) (t : Table) := view addr fs s (blend (known addr fs) z.1 t)

variable (z : World) (v : VisitData (width s) (addr s))

theorem before {A : Type} {g : Table → A} (hg : Unread (width s) (addr s) g) :
    Unread (width s) (addr s) (g ∘ project addr fs s z) := by
  intro t u e
  refine hg _ _ fun k hk => ?_
  simp only [project,view,blend,e k hk]

def prepare : VisitData (width s) (addr s) where
  x := v.x ∘ project addr fs s z
  request := v.request ∘ project addr fs s z
  extra := v.extra ∘ project addr fs s z
  upper := v.upper ∘ project addr fs s z
  previous := Wire.Opening.statefulVisit (width s) (addr s) v.x v.request ∘ project addr fs s z
  previousFail := Wire.Opening.statefulFail (width s) (addr s) v.x v.request ∘ project addr fs s z
  saved := fun _ => z.2.1 s.2
  available := before addr fs s z v.available
  before := before addr fs s z v.before
  within := fun _ => v.within _

theorem same (h : ¬ used fs s) (t : Table) (b : Wire.Bases) :
    Wire.tape (width s) (addr s) b (Wire.zeroFill t) =
      Wire.tape (width s) (addr s) b (Wire.zeroFill (project addr fs s z t)) := by
  apply (Wire.searchReader (width s) (addr s) b).localRead
  intro k hk
  cases k with
  | inr i => rfl
  | inl k =>
    have e : cell addr s k := hk
    change t k = project addr fs s z t k
    simp [project,view,blend,e,accessible addr fs h e]

theorem agreed (h : ¬ blocked fs s) (x : World) :
    (prepare addr fs s z v).attempt (decide (used fs s)) x.1 (path s x.2) =
      v.attempt false (view addr fs s (mix addr fs z x).1) (path s (mix addr fs z x).2) := by
  obtain ⟨a,b⟩ := eligible fs h
  by_cases u : used fs s
  · have g : lower fs s.2 := u
    simp only [decide_eq_true u,VisitData.attempt,VisitData.failed,VisitData.count,
      VisitData.path,prepare,Function.comp_apply,if_true,Bool.false_eq_true,if_false,
      path,mix,forest,blend,if_pos g,if_neg a,if_neg b,project]
  · have g : ¬ lower fs s.2 := u
    have kept : Wire.Opening.relevant (width s) (addr s) x.1 =
        Wire.Opening.relevant (width s) (addr s) (project addr fs s z x.1) := by
      apply Wire.Opening.localized
      intro k hk
      have e : cell addr s k := hk
      simp [project,view,blend,e,accessible addr fs u e]
    simp only [decide_eq_false u,VisitData.attempt,VisitData.failed,VisitData.count,
      VisitData.path,prepare,Function.comp_apply,Bool.false_eq_true,if_false,
      Wire.Opening.statefulVisit,Wire.Opening.statefulFail,Wire.Opening.stateAt,kept]
    simp only [path,mix,forest,blend,if_neg g,if_neg a,if_neg b,project]

variable {addr} {H : Type} (d : Instructions H addr)

def conditioned : Instructions H addr where
  mark := d.mark
  task a p := prepare addr fs p z (d.task a p)
  next := d.next

#print axioms agreed
end
end Uniform2754.Calls.Fixed
