import Uniform2752LargeFirstShiftCost
import Uniform2752RetainedSheet

/-! RetainedContact2752 §7. Reorient the actual rank draws while
keeping the target and helper indices and all arrival slots. This
preserves both outputs of evaluation, before summing the atom. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000

variable {n c m : ℕ} {S : Miss} {f : Option (Fin 4)}

def rotate (b d : Fin 4 → Bool) : Draw n ≃ Draw n :=
  Equiv.prodCongr (Equiv.refl _) ((relative b).trans (relative d).symm)

theorem read_rotate (ys : Fin n → Digits) (t : Digits) (b d : Fin 4 → Bool)
    (r : Fin 5) (x : Draw n) :
    readDraw ys t d r (rotate b d x) = readDraw ys t b r x := by
  change lookupRun r.val t (ys x.1) (firstDiff r.val 4 0 (relative d ((relative d).symm (relative b x.2)))) = _
  rw [Equiv.apply_symm_apply]
  rfl

def rotateSamples (b d : Fin 4 → Bool) : Samples n S f c m ≃ Samples n S f c m :=
  Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) (rotate b d))
    (Equiv.prodCongr
      (Equiv.arrowCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (rotate b d)))
      (Equiv.arrowCongr (Equiv.refl _) (rotate b d)))

theorem read_map {X : Type} (a b : Fin c → X → Run) (v w : Fin c → X)
    (h : ∀ i, a i (v i) = b i (w i)) :
    readRuns a v = readRuns b w := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [readRuns,readRuns,h 0]
    exact congrArg (attach _) (ih _ _ _ _ fun i => h i.succ)

theorem forced_rotate (ys : Fin n → Digits) (t : Digits) (b d : Fin 4 → Bool)
    (f : Option (Fin 4)) (x : Fin (must f) → Draw n) :
    forcedRead ys t d f (fun i => rotate b d (x i)) = forcedRead ys t b f x := by
  cases f with
  | none => rfl
  | some a => simp only [forcedRead,read_rotate]

theorem eval_rotate (ys : Fin n → Digits) (t : Digits) (b d : Fin 4 → Bool)
    (x : Samples n S f c m) :
    evaluate ys t d S f (rotateSamples b d x) = evaluate ys t b S f x := by
  have l : readRuns (fun _ => readDraw ys t d 0) (rotateSamples b d x).1 =
      readRuns (fun _ => readDraw ys t b 0) x.1 :=
    read_map _ _ _ _ fun i => read_rotate ys t b d _ (x.1 i)
  have r : readRuns (fun _ => readArr ys t d S) (rotateSamples b d x).2.1 =
      readRuns (fun _ => readArr ys t b S) x.2.1 :=
    read_map _ _ _ _ fun i => read_rotate ys t b d (x.2.1 i).1.val.succ (x.2.1 i).2
  have a : forcedRead ys t d f (rotateSamples b d x).2.2 = forcedRead ys t b f x.2.2 :=
    forced_rotate ys t b d f x.2.2
  simp only [evaluate,l,r,a]

theorem atom_equiv (ys : Fin n → Digits) (b d : Fin 4 → Bool)
    (L : Law) (f : Option (Fin 4)) (i h : FirstState) (m : Fin 15) (p : Miss → ℚ) :
    ∃ e : Atoms n L f i m ≃ Atoms n L f i m,
      ∀ x, atom ys b L f i h m p x = atom ys d L f i h m p (e x) := by
  refine ⟨Equiv.prodCongr (Equiv.refl _) (rotateSamples b d),fun x => ?_⟩
  change _ = atom ys d L f i h m p (x.1,rotateSamples b d x.2)
  simp only [atom,eval_rotate]

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank

/-! RetainedContact2752 §9. The state records the center count
and the three activity flags. Keep the arrival count as the label
so both cut tests see the same number of exits. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Concrete
open Finset FirstCover SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

abbrev Step := Paths.Step FirstState (Fin 15)

def allow (k : Fin 3) (q e : ℕ) (z : Fin 11) (outer : Bool)
    (i h : FirstState) (m : Fin 15) :=
  localCap k e z i h m ∧ (outer = true ∨
    (e ≠ 1 ∧ localCap k (past (fourth k q) e) z i h m))

def step (k : Fin 3) (q e : ℕ) (z : Fin 11) (x y : Entry) : Step where
  x := x.pay
  y := y.pay
  x0 := x.pos
  y0 := y.pos
  keep := allow k q e z
  nested _ _ _ h := ⟨h.1,Or.inl rfl⟩

theorem keep_cut (k : Fin 3) (q e : ℕ) (z : Fin 11) (b : Bool)
    (x : Entry) (i h : FirstState) (m : Fin 15) :
    (if allow k q e z b i h m then x.pay i h m else 0) =
    if b = false ∧ e = 1 then 0 else x.cut k z (past (fourth k q) e) e b i h m := by
  cases b <;> by_cases a : e = 1 <;> simp [allow,Entry.cut,a]

theorem accept_get (b : Bool) (ts : List Step)
    (s : Fin (ts.length+1) → FirstState) (a : Fin ts.length → Fin 15) :
    Paths.accepts b ts (s 0) (fun i => (s i.succ,a i)) ↔
    ∀ i, (ts.get i).keep b (s i.castSucc) (s i.succ) (a i) := by
  induction ts with
  | nil => simp [Paths.accepts]
  | cons t ts ih =>
    change _ ↔ ∀ i : Fin (ts.length+1), ((t::ts).get i).keep b (s i.castSucc) (s i.succ) (a i)
    rw [Paths.accepts,Fin.forall_fin_succ]
    exact and_congr_right fun _ => ih (fun i => s i.succ) (fun i => a i.succ)

def full (T : Fin 11 → Step) (t : Timeline) : Paths.Full (List.ofFn T) :=
  (t.state 0,fun z =>
    let i := Fin.cast (List.length_ofFn (f := T)) z
    (t.state i.succ,t.arrivals i))

theorem full_injective (T : Fin 11 → Step) : Function.Injective (full T) := by
  intro t u h
  have at0 : t.state 0 = u.state 0 := congrArg Prod.fst h
  have rest (z : Fin 11) : (t.state z.succ,t.arrivals z) =
      (u.state z.succ,u.arrivals z) :=
    congrArg (fun x => x.2 (Fin.cast (List.length_ofFn (f := T)).symm z)) h
  have eq : t.state = u.state := by
    funext i
    refine Fin.cases at0 (fun z => ?_) i
    exact congrArg Prod.fst (rest z)
  have arr : t.arrivals = u.arrivals := funext fun z => congrArg Prod.snd (rest z)
  cases t
  cases u
  congr

theorem accept_full (T : Fin 11 → Step) (t : Timeline) (b : Bool) :
    Paths.accepts b (List.ofFn T) (full T t).1 (full T t).2 ↔
      within (fun z => (T z).keep b) t.state t.arrivals := by
  let s := fun i : Fin ((List.ofFn T).length+1) =>
    t.state (Fin.cast (congrArg Nat.succ List.length_ofFn) i)
  let a := fun i : Fin (List.ofFn T).length => t.arrivals (Fin.cast List.length_ofFn i)
  refine (accept_get b (List.ofFn T) s a).trans ?_
  constructor
  · intro h z
    have p := h (Fin.cast (List.length_ofFn (f := T)).symm z)
    rw [List.get_ofFn] at p
    exact p
  · intro h z
    rw [List.get_ofFn]
    exact h (Fin.cast List.length_ofFn z)

theorem selected (k : Fin 3) (q e : ℕ) (x y : Fin 11 → Entry)
    (he : e ∈ MiddleBand.endpoints false (fourth k q))
    (t : Timeline) (ht : FirstCover.admissible k q e t) :
    let T := fun z => step k q e z (x z) (y z)
    Paths.selected (List.ofFn T) (full T t) := by
  dsimp only [Paths.selected]
  rw [accept_full,accept_full]
  have hi := (within_iff k e t).mpr ht.2.1
  refine ⟨fun z => ⟨hi z,Or.inl rfl⟩,fun h => ?_⟩
  have lo (z : Fin 11) := (h z).2.resolve_left (by decide)
  have pastBound := (within_iff k (past (fourth k q) e) t).mp (fun z => (lo z).2)
  exact ((first_bracket_iff he).mp ht.2).2.elim (lo 0).1 (not_lt.mpr pastBound)

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Concrete

/-! Use the same route and sample spaces as the scheduled tariff.
Only the direction argument varies in the permutation of a block. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Concrete
open Finset FirstCover SweepMatrix Contacts
open FirstCover.UnionLaw FirstCover.Refresh Contacts.Sieve.Large
open _root_.Short2755.Primary.RootGame.Alias29.Paths
open Uniform2752InteriorBandTariff
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
variable {q : ℕ}

def spec (p : Tariff) (P : FirstCover.Plan q) (K : Consts) (z u d : ℕ) : Physical.Data q where
  Timeline := FirstCover.Timeline
  Shift := UnionLaw.Shift
  Route := List Arc
  routes := FirstCover.routes
  triple := FirstCover.triple
  nearTag := FirstCover.nearTag
  limit _ h := FirstCover.near_limit (mem_filter.mp h).2
  initial := p.initial
  admissible k e := FirstCover.admissible k q e
  incoming t := (t.state 0).1.val
  terminalRate := p.terminalRate
  routeAt k j t S := fun {_} δ => Tariff.routeAt P k j t S K (termList K q z u d) δ
  Sample := p.Sample
  blockCost := p.blockCost
  orientation := by
    intro k j t a b c i
    unfold Tariff.blockCost
    dsimp only
    exact Rank.atom_equiv ..

variable (p : Tariff) (P : FirstCover.Plan q) (K : Consts) (z u d : ℕ)
  (k : Fin 3) (j : ℕ) (t : FirstCover.Timeline)

theorem entry_eq (c : Change) (i : Fin 11) :
    (spec p P K z u d).entry k j t c i =
      p.entry k j t (fun _ _ => false) i (Cases.compulsory c i) (Cases.erased c i) := by
  change (∑ x, p.blockCost k j t (fun _ _ => false) c i x) = _
  unfold Tariff.blockCost Tariff.entry
  dsimp only
  exact Rank.sum_atom ..

theorem entry_nonneg (c : Change) (i : Fin 11) :
    0 ≤ (spec p P K z u d).entry k j t c i := by
  change 0 ≤ ∑ x, p.blockCost k j t (fun _ _ => false) c i x
  exact sum_nonneg fun x _ => p.blockCost0 k j t _ c i x

theorem locality : (spec p P K z u d).IsLocal k j t := by
  intro i a r h
  simp only [entry_eq,Cases.compulsory,Cases.erased,Cases.block_slot,if_neg h,
    and_self]

theorem update_eq (i : Fin 11) :
    (spec p P K z u d).update k j t i = p.changed k j t (fun _ _ => false) i := by
  simp only [Physical.Data.update,entry_eq,Cases.compulsory,Cases.erased,
    Cases.block_slot,Cases.step_slot,Tariff.changed,sum_add_distrib]
  rfl

def layer (q e : ℕ) (i : Fin 11) : Step :=
  let s := (p.rates k).slots p.initial j i
  step k q e i (s.ordinary j i) (s.modified j i)

theorem entry_le (e : ℕ) (i : Fin 11) :
    (spec p P K z u d).entry k j t .normal i ≤
      (layer p k j q e i).x (t.state i.castSucc) (t.state i.succ) (t.arrivals i) := by
  rw [entry_eq]
  simp only [Tariff.entry,Rank.direct_eq]
  exact Slots.ordinary_le (s := (p.rates k).slots p.initial j i)
    (p.realized k i) j i _ _ _

theorem update_le (e : ℕ) (i : Fin 11) :
    (spec p P K z u d).update k j t i ≤
      (layer p k j q e i).y (t.state i.castSucc) (t.state i.succ) (t.arrivals i) := by
  rw [update_eq]
  simp only [Tariff.changed,Tariff.entry,Rank.direct_eq]
  exact Slots.modified_le (s := (p.rates k).slots p.initial j i)
    (p.realized k i) j i _ _ _

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Concrete

/-! The cap is an input on individual ticket fibers. The second
inequality needed for a row is a separate directed-cost check. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Concrete
open Finset FirstCover SweepMatrix Contacts
open FirstCover.UnionLaw FirstCover.Refresh Contacts.Sieve.Large
open _root_.Short2755.Primary.RootGame.Alias29.Paths
open Uniform2752InteriorBandTariff
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
variable {q : ℕ}

theorem layer_selected (p : Tariff) (k : Fin 3) (e j : ℕ)
    (he : e ∈ MiddleBand.endpoints false (fourth k q))
    (t : FirstCover.Timeline) (ht : FirstCover.admissible k q e t) :
    Paths.selected (List.ofFn (layer p k j q e)) (full (layer p k j q e) t) :=
  selected k q e (fun i => ((p.rates k).slots p.initial j i).ordinary j i)
    (fun i => ((p.rates k).slots p.initial j i).modified j i) he t ht

variable (p : Tariff) (P : FirstCover.Plan q) (k : Fin 3) (e j : ℕ) (b : Bool)
  (hj : j < 36) {z u d : ℕ} (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
  (K : Consts) (hu : 0 < K.weight)
  (check : ∀ s, s < 36 → j < s →
    Sieve.Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true)
  (cap : (spec p P K z u d).physicalCap k e j b)

include hj vz book hu check cap in
theorem fibers (t : FirstCover.Timeline) (ht : FirstCover.admissible k q e t)
    (S : Finset (Fin q)) (hs : S.card = (t.state 0).1.val) :
    avg (fun x => Start.fiber (Start.unpackTicket k) (Event.owner k x) S
      (fun a => Start.fee P k e j b t a x)) ≤
      (((Event.width k - 1)^(q-(t.state 0).1.val) : ℕ) : ℚ) *
        scheduleBill (p.rates k) Rank.alphabet p.initial k q e j t :=
  Tariff.covers_histories p P k e j b hj vz book K hu check cap t ht S hs

include hj vz book hu check cap in
theorem fixed_bound (t : FirstCover.Timeline) (ht : FirstCover.admissible k q e t) :
    FirstCover.fixedValue P k e j b t ≤ firstMass k q (t.state 0) *
      scheduleBill (p.rates k) Rank.alphabet p.initial k q e j t :=
  Start.initial P k e j b t ht _ (fibers p P k e j b hj vz book K hu check cap t ht)

include vz book hu in
theorem quoted {J : Finset ℕ} (R : FirstCover.Rate) (limit : ℕ → ℕ → Bool → ℚ)
    (price : ℕ → ℕ → Bool → Tariff) (valid : ∀ j ∈ J, j < 36)
    (complete : ∀ j ∈ J, ∀ s, s < 36 → j < s →
      Sieve.Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true)
    (physical : ∀ e ∈ MiddleBand.endpoints false (fourth k q), ∀ j ∈ J,
      ∀ b, FirstCover.supported k j b →
        (spec (price e j b) (firstPlan q (R e j b)) K z u d).physicalCap k e j b)
    (budget : ∀ e ∈ MiddleBand.endpoints false (fourth k q), ∀ j, ∀ hj : j ∈ J,
      ∀ b, FirstCover.supported k j b →
        ((price e j b).row k q e j (valid j hj)).directedCost k q e ≤ limit e j b) :
    FirstCover.Quoted k q J R limit :=
  Tariff.quoted R limit price valid (fun e he j hj b hb =>
    fibers (price e j b) (firstPlan q (R e j b)) k e j b (valid j hj) vz book K hu
      (complete j hj) (physical e he j hj b hb)) budget

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Concrete
