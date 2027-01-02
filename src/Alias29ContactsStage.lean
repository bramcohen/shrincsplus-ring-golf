import Alias29ContactsSparse
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
section
variable {X : Type} {a w : Path} {r : Run} {s : ℕ}

def destination (w : Path) (s : ℕ) (r : Run) :=
  requirement (w.site (s+r.first)) (w.dir (s+r.first)) (r.atSlot r.first)

theorem contact (hr : Models a w s r) (h : r.toll=1) :
    Used (unitTape a) w (s+r.first) () ∧ a.site (s+r.first)=(destination w s r).1 := by
  have d : r ≠ .dark := by rintro rfl;contradiction
  have q := Run.span hr.1 d
  have e := hr.2 r.first (by omega)
  have m := Run.arriving hr.1 h
  rw [← e] at m
  refine ⟨(arrivalEq ..).mp m,?_⟩
  rw [destination,← e]
  exact congrArg Prod.fst (forced m)

variable (p : X → Path) {S T : Finset X} {M : ℚ}

theorem rootTransfer (old : Sparse p blank S s M) (sub : T ⊆ S)
    (hs : s+4 ≤ 44) (valid : r.valid) (d : r ≠ .dark) (h : r.toll=0)
    (models : ∀ x ∈ T, Models (p x) w s r) :
    Sparse p blank T (s+r.finalBit) (M * (r.atom 1).copies/16) := by
  have z : r.first = 0 := by cases r <;> simp_all [Run.first,Run.toll]
  have q := Run.span valid d
  have a := sparseStep p (fun _ => ()) {()} old sub models (by omega) (n:=0)
    (by omega) (by omega) (by simp) (fun _ _ _ _ _ => ⟨rfl,Subsingleton.elim _ _⟩)
  apply sparseMono p a (Finset.Subset.refl _)
  simpa using scale (R:=1) (F:=1) (L:=s+r.finalBit-s) (d:=s) (n:=0)
    valid d (by omega) (sparseNonneg p old) (by simp [h]) rfl

theorem backTransfer {b a i : ℕ} {wide : Bool} (mark : Bool)
    (old : Sparse p blank S (4*a+i+1) M) (sub : T ⊆ S) (hi : i < 4)
    (hb : b < 11) (past : a < b)
    (release : ∀ x ∈ S, Release (unitTape (p x)) w (4*a+i) () wide)
    (same : ∀ x ∈ S, ∀ y ∈ S, (p x).site (4*a+i+1)=(p y).site (4*a+i+1))
    (ne : T.Nonempty) (h : r.toll=1) (models : ∀ x ∈ T, Models (p x) w (4*b) r) :
    Sparse p blank T (4*b+r.finalBit)
      (M * (credit wide mark * incomingRate (b-a) r.first mark / 4096 : ℚ) *
        (r.atom 1).copies/16) := by
  obtain ⟨x,hx⟩ := ne
  have valid := (models x hx).1
  have d : r ≠ .dark := by rintro rfl;contradiction
  have q := Run.span valid d
  let n := 4*b+r.first-(4*a+i+1)
  have time : 4*a+i+1+n=4*b+r.first := by unfold n;omega
  let z := destination w (4*b) r
  let F := fiber ((p x).site (4*a+i+1)).val n z.1.val
  have m := sparseStep p (fun y => read (p y) (4*a+i+1) n) F old sub models
    (by omega) time (by omega) (by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have v := position (p y) (4*a+i+1) n
      rw [time,same y (sub hy) x (sub hx),(contact (models y hy) h).2] at v
      exact v.symm) (fun _ _ _ _ e => ⟨rfl,e⟩)
  apply sparseMono p m (Finset.Subset.refl _)
  refine scale valid d time (sparseNonneg p old) ?_ rfl
  have c := ordinary _ w (release x (sub hx)) (contact (models x hx) h).1 hi
    (by omega) time mark
  have k := (Nat.mul_le_mul_right 4096 (show F.card ≤ ceiling (2^n) from fiberCap ..)).trans c
  rw [h,pow_succ,div_mul_eq_mul_div,le_div_iff₀ (by norm_num),mul_comm _ (2:ℚ)]
  exact_mod_cast k

#print axioms rootTransfer
#print axioms backTransfer
end

section
variable {X : Type} (p : X → Path) {w : Path} {S T : Finset X} {M : ℚ}
  {u : ℕ} (key : X → Fin u)

theorem firstTransfer {b : Fin 11} {r : Run} (hu : Width u) (hw : (w.site 0).val < u)
    (old : Sparse p key S 0 M) (sub : T ⊆ S)
    (start : ∀ x ∈ S, (p x).site 0 ≠ w.site 0 ∧ ((p x).site 0).val = (key x).val)
    (ne : T.Nonempty) (h : r.toll=1) (models : ∀ x ∈ T, Models (p x) w (4*b.val) r) :
    r ∈ activeRuns (starts u b.val) (decide (2 ≤ r.first)) ∧
    Sparse p blank T (4*b.val+r.finalBit)
      (M * (startRate u b.val * ((u-1:ℕ):ℚ)) * (r.atom 1).copies/16) := by
  obtain ⟨x,hx⟩ := ne
  have valid := (models x hx).1
  have d : r ≠ .dark := by rintro rfl;contradiction
  have q := Run.span valid d
  let z := (destination w (4*b.val) r).1
  let n := 4*b.val+r.first
  let F := firstFiber u n (w.site 0).val z.val
  have hp : ((unitTape (p x)).pos () 0).val < u := by
    change ((p x).site 0).val < u
    rw [(start x (sub hx)).2];exact (key x).isLt
  have c := priceOrigin (unitTape (p x)) w (b:=b) (j:=⟨r.first,by omega⟩) hu hp hw
    (contact (models x hx) h).1 z
  refine ⟨Run.active valid h _ c.1,?_⟩
  have m := sparseStep p (fun y => (key y,read (p y) 0 n)) F old sub models
    (by omega) (by unfold n;omega) (by omega) (by
      intro y hy
      obtain ⟨e,g⟩ := start y (sub hy)
      refine mem_filter.mpr ⟨mem_univ _,fun eq => e (Fin.ext (g.trans eq)),?_⟩
      have v := position (p y) 0 n
      rw [zero_add,g] at v
      exact v.symm.trans (congrArg Fin.val (contact (models y hy) h).2))
    (fun _ _ _ _ e => Prod.mk.inj e)
  apply sparseMono p m (Finset.Subset.refl _)
  refine scale (n:=n) (d:=0) valid d (Nat.zero_add _) (sparseNonneg p old) ?_ rfl
  rw [h,pow_succ]
  refine c.2.trans (le_of_eq ?_)
  push_cast
  dsimp only [n]
  ring

#print axioms firstTransfer
end

inductive Stage where
  | centered
  | pending
  | released (a i : ℕ) (wide mark : Bool)
deriving Repr, DecidableEq

namespace Stage
def live : Stage → Bool
  | centered => true
  | _ => false

def factor (u : ℕ) : Stage → ℕ
  | centered => 1
  | pending => u-1
  | released _ _ wide mark => credit wide mark

def rate (u b i : ℕ) : Stage → ℚ
  | centered => 1
  | pending => startRate u b
  | released a _ _ mark => incomingRate (b-a) i mark / (4096:ℚ)

def guardRate : Stage → ℚ
  | centered => 0
  | pending => 1/2048
  | released a _ _ mark => terminalRate (11-a) mark / (2048:ℚ)

def after (b : ℕ) (r : Run) (mark : Bool) (old : Stage) : Stage :=
  if r = .dark then old else if (r.atSlot 3).live then centered
  else released b (r.finalBit-1) r.wide mark

theorem factorPos (g : Stage) {u : ℕ} (hu : Width u) : 0 < g.factor u := by
  cases g with
  | centered => exact Nat.zero_lt_one
  | released => exact charged _ _
  | pending => rcases hu with rfl|rfl|rfl <;> decide

theorem ratePos (g : Stage) (u b i : ℕ) : 0 ≤ g.rate u b i := by
  cases g <;> simp only [rate,startRate] <;> positivity

theorem guardPos (g : Stage) : 0 ≤ g.guardRate := by
  cases g <;> simp only [guardRate] <;> positivity

end Stage

variable {X : Type} {u : ℕ} (p : X → Path) (key : X → Fin u)
  (w : Path) (S : Finset X) (b : ℕ) (M : ℚ)

def History (g : Stage) : Prop :=
  (∀ x ∈ S, (p x).site (4*b) = w.site (4*b) ↔ g.live = true) ∧
  match g with
  | .centered => Sparse p blank S (4*b) M
  | .pending => Sparse p key S 0 (M/((u-1:ℕ):ℚ)) ∧
      ∀ x ∈ S, (p x).site 0 ≠ w.site 0 ∧ ((p x).site 0).val = (key x).val
  | .released a i wide mark => Sparse p blank S (4*a+i+1) (M/credit wide mark) ∧
      a < b ∧ i < 4 ∧ ∀ x ∈ S, Release (unitTape (p x)) w (4*a+i) () wide

theorem sameSite {a z : Path} {t : ℕ} {wide : Bool}
    (e : Release (unitTape a) w t () wide) (f : Release (unitTape z) w t () wide) :
    a.site (t+1)=z.site (t+1) := by
  have := (a.site (t+1)).isLt
  have := (z.site (t+1)).isLt
  simp only [Release,unitTape,Geometry.same] at e f
  exact Fin.ext (by omega)

theorem current {a : Path} {r : Run} (m : Models a w (4*b) r) :
    (a.site (4*b)=w.site (4*b) ↔ (r.atSlot 0).central=true) ∧
    (a.site (4*(b+1))=w.site (4*(b+1)) ↔ (r.atSlot 3).live=true) := by
  rw [←m.2 0 (by decide),←m.2 3 (by decide),carry,sameCenter,sameCenter]
  simp [Nat.mul_add]

theorem liveResult {r : Run} (d : r ≠ .dark) (g : Stage) (mark : Bool) :
    (g.after b r mark).live = (r.atSlot 3).live := by
  rw [Stage.after,if_neg d]
  cases (r.atSlot 3).live <;> rfl

theorem darkStep {T : Finset X} {g : Stage} (old : History p key w S b M g)
    (sub : T ⊆ S) (m : ∀ x ∈ T, Models (p x) w (4*b) .dark) :
    History p key w T (b+1) M g := by
  have c : ∀ x ∈ T, (p x).site (4*(b+1))= w.site (4*(b+1)) ↔ g.live=true := by
    intro x hx
    obtain ⟨a,z⟩ := current w b (m x hx)
    exact z.trans (a.symm.trans (old.1 x (sub hx)))
  refine ⟨c,?_⟩
  cases g with
  | centered =>
    intro V v _
    have e : V = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact Bool.false_ne_true ((current w b (m x (v hx))).1.mp ((old.1 x (sub (v hx))).mpr rfl))
    simpa [e] using sparseNonneg p (show Sparse p blank S (4*b) M from old.2)
  | pending => exact ⟨sparseMono p old.2.1 sub le_rfl,fun x h => old.2.2 x (sub h)⟩
  | released a i wide mark =>
    exact ⟨sparseMono p old.2.1 sub le_rfl,Nat.lt_succ_of_lt old.2.2.1,old.2.2.2.1,
      fun x h => old.2.2.2.2 x (sub h)⟩
theorem liveStop {r : Run} (v : r.valid) (h : (r.atSlot 3).live=true) :
    r.finalBit=4 ∧ r.wide=false := by
  cases r <;> simp only [Run.atSlot,Run.wide,Run.valid,Run.finalBit] at *
    <;> (try split_ifs at h) <;> simp only [Event.live,Bool.false_eq_true] at * <;> first | contradiction | simp only [and_true] <;> omega

def boost (mark : Bool) : ℕ := if mark then 1 else 2

theorem boostEq (r : Run) (mark : Bool) :
    (r.atom (boost mark)).copies = (r.atom 1).copies * credit r.wide mark := by
  cases r <;> cases mark <;> simp [boost,Run.atom,credit,Run.wide]

theorem chargeStep {g : Stage} {r : Run} (mark : Bool) (v : r.valid) (d : r ≠ .dark)
    (bound : Sparse p blank S (4*b+r.finalBit) M)
    (m : ∀ x ∈ S, Models (p x) w (4*b) r) :
    History p key w S (b+1) (M * credit r.wide mark) (g.after b r mark) := by
  constructor
  · intro x hx
    rw [liveResult b d]
    exact (current w b (m x hx)).2
  rw [Stage.after,if_neg d]
  split_ifs
  · rename_i h
    have l := liveStop v h
    rw [l.1] at bound
    rw [l.2]
    change Sparse p blank S (4*(b+1)) (M*credit false mark)
    simpa [Nat.mul_add,credit] using bound
  rename_i h
  dsimp only
  have o := (Run.outOrLive v d).resolve_left (fun e => h e.1)
  have q := Run.span v d
  refine ⟨?_,by omega,by omega,?_⟩
  · have z : (credit r.wide mark:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := charged r.wide mark;omega)
    rw [show 4*b+(r.finalBit-1)+1=4*b+r.finalBit by omega,mul_div_cancel_right₀ _ z]
    exact bound
  intro x hx
  have e := (m x hx).2 (r.finalBit-1) (by omega)
  rw [←e] at o
  rw [←o.2]
  exact leave _ _ _ o.1

#print axioms chargeStep
#print axioms darkStep
end Short2755.Primary.RootGame.Alias29.Reentry
