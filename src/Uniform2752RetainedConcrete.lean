import Uniform2752LargeFirstBook29
import Uniform2752InteriorBandTariffCheck
import Uniform2752RetainedRankPacking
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

/-! RetainedCompact2752. Subtract the two directed integers at their
common precision. Each entry can be used at most once in the bill. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Compact
open Finset Contacts Batch MiddleBand
open _root_.Short2755.Primary.RootGame.Alias29.Paths
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

structure Item where
  endpoint : ℕ
  date : ℕ
  triple : Bool
  delta : ℕ

def total : List Item → ℕ
  | [] => 0
  | a :: l => a.delta + total l

def units (e j : ℕ) (b : Bool) : List Item → ℕ
  | [] => 0
  | a :: l => (if e = a.endpoint then if j = a.date then if b = a.triple then a.delta
      else 0 else 0 else 0) + units e j b l

theorem covered (E J : Finset ℕ) (l : List Item) :
    (∑ e ∈ E, ∑ j ∈ J, ∑ b : Bool, units e j b l) ≤ total l := by
  induction l with
  | nil => simp [units,total]
  | cons a l ih =>
    simp only [units,total,sum_add_distrib]
    refine Nat.add_le_add ?_ ih
    simp only [sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,if_true]
    split_ifs <;> omega

def denom (k : Fin 3) (q : ℕ) : ℚ := (Event.width k : ℚ)^q * 2^200

def amount (k : Fin 3) (q : ℕ) (l : List Item) (e j : ℕ) (b : Bool) :=
  (units e j b l : ℚ) / denom k q

theorem dominates (k : Fin 3) (q : ℕ) (l : List Item) (J : Finset ℕ)
    (cap : ℕ → ℕ → Bool → ℚ)
    (bound : ∀ e ∈ endpoints false (FirstCover.fourth k q), ∀ j ∈ J,
      ∀ b, FirstCover.supported k j b → cap e j b ≤ amount k q l e j b) :
    FirstCover.bill k q J cap ≤ (total l : ℚ) / denom k q := by
  let E := endpoints false (FirstCover.fourth k q)
  refine le_trans (b := ∑ e ∈ E, ∑ j ∈ J, ∑ b : Bool, amount k q l e j b) ?_ ?_
  · unfold FirstCover.bill
    refine sum_le_sum fun e he => sum_le_sum fun j hj => sum_le_sum fun b _ => ?_
    split
    · exact bound e he j hj b (by assumption)
    · unfold amount denom
      positivity
  · simp only [amount,← sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast covered E J l) (by unfold denom; positivity)

theorem weighted (k : Fin 3) (q : ℕ) (l : List Item) (J : Finset ℕ) (s : ℚ) :
    W k q * (FirstCover.bill k q J (amount k q l) + s) ≤
      W k q * ((total l : ℚ) / denom k q + s) :=
  mul_le_mul_of_nonneg_left (add_le_add
    (dominates k q l J _ (fun _ _ _ _ _ _ => le_rfl)) le_rfl) (W_nonneg k q)

-- QuoteList2752. Early omits the first four true flags.
private def readAmounts (n data : Nat) : List Item :=
  (List.range (9*n)).map fun i =>
    let r := i % n
    let t := if n = 20 then r+52 else if r < 4 then 2*r else r+4
    ⟨[1,2,3,4,5,8,13,20,33].getD (i/n) 0, t/2, decide (t%2 = 1),
      ((data >>> (36*i)) % 2^36) <<< 201⟩

def early : List Item := readAmounts 48 0x100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000200000000100000000200000000100000000200000000100000000200000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000100000000200000000100000000200000000100000000200000000100000000300000000100000000500000000100000000500000000100000000500000000100000000800000000100000001500000000100000001200000000100000000d00000000100000000600000000100000000100000000100000000100000248200000f8ba000002bde0000145e3000005230000024bd20000046d700001faf800000477400002461400000568100002f54500000a282000055ee1000008c7d0000462bc000008b9200004aaa300000a72200005c7b400001501e0000bcd3a00001235100009aa5f0000126140000a879800001265f0000d62c800002631800019fd16000021226000156aab000021a90000178e2300000eeee0002141e4000027a6100052f70b00002149d00043675a00001e66e0002b7fdb00000aa20000119ad5000002065000000a7900000002200000000100037042400108c9a50003fd63500150ac380007b52fa0026db9fe00066731a00207119100063b9e000244a88f00075df8a002e2cc62000e3bd160054657f1000bf9bdd0042852e5000ba0bf70045b3e68000db7191005434e32001cb3fe600aa8c99500181434e00898ada800176db0600902371600165762f00b3b943e002efbf17015d2f98c00273e8420115037cd00265a69101229a20300175ddab0185cac7d003b05a190396e45aa00307be5902d16e42a002b253a701c63ae8d000e4b13900b1a585d0001995ba0000b2ce700000890f0000007410009385760024ce749000ab46be002de23240014bb04400552d2da00112e0ff004685c8b00105f614004cf3d0d0012f16c100614c8a100250f0ce00b4696dc001e9fbf6008b1b393001d62b0c008e9fa2000221cf2d00a91b765004940ca7016fd534c003cafe2001211012d003a77396012c362410035a33a9016d402060071dc73e02bed129e005d8db7f0227b5fcf0058bf971023d1757500436368c02d93ebdb00a5a6444068816fe000866ae680500bfb32007464c2a02ec09bda0026068340114538ae00026ceb80001299e9000023ab600000472e002a2139a009ae4d85003060ba000c0bd645005ef4b8a016a8635a004d818df0125e8cdd004941b2901432fbff0054f5b970199145e500a63ed4202f699a780089413ac023fff4a0008343868025137f9800967b1b002c3b0c500145ad67c060765108010d716d204b20fd200102fe8a004d5b305400eaa53cf05e6640f001ec0ca8a0b691619d01949dd9408dbff68b018192126090f62562013a809190b73ae3d902eec9ee9198590286025f6b9c6136666f7a020a252450b467318400a6cdca90409e63f4000a1bdb000058efff000124da900005d0d5009b78f0602147f93500b2a22c102a19e3a9015c7361004e87fcf4011c3b92703edd113f010d9d6fc04553058b01386ba81058a94b1b025d8da3a0a3a1489401f3ff82207be930fc01dcc7d3507fa5eb5a0225086eb09a094df7049f573f114a4fe0c803cc2088d0fd89925003a568e6c10a5a1ef0034069171148951c3206ca177c026cc26a0705960914e1d630f116053b476cd1e5bc92d404a83d7412650a79120a621e7144f4e370210853e8b923bedda3bc07229ec1121dea49640236e5d9e0bcfebf9a0027273e00019209ae00098dc0500064d32d01e85dc9f060e759c2023060c1107a0bd7fb043c654410e1488e40037046ca00b6322c79034d2caac0c6e096ca03cb2f1900fdf221c0075c98ea41d02baeca060a1ae8d160a45c0c05c4402671692735e70693a56051b27bde030e22eb57b3a8f5407b0b8c9b7d52c69537030b0e7b63b2ed7bc3ad09b323f4b38b9b85b413ca63c2b6ab12c40e10292894c4fd596e790f32b02a151403be670e5d31afc646b9fb401cd02eea9bb4ad9a7916f8c15738cc06bca3135d93b124e296b87405c82b0d719d76e2ae0082aed5f0060f803c003d76040003b682c2012106af60366cf88c013eb4c3603fe27af102a4e003608136f63b0213ef9de06694290901eb9ebe706c857090021d60e0607de0f492047b3c0300ff7a24cf0391cae450be1cc7df034b75c000b8b7920103a49cd970d173c32e087ff5bad1e27506e806cdf7c901701ddbd406490b11716be80f44053cafea319c21dcf70b4d9544b339bb7d0308fc5828b2675f4d2b081d16a0925e03246707c25c654299e1374c0f3ad99d74c6e400ce0bb69cac9381adf2fa09a49c5421ecd2969302e783e8a0a11daaa7004d909f6004129307003adcd730042801ea

def middle : List Item := readAmounts 20 0x10000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000013750000022ec000000f18000002fb2000000dd1000002447000000f57000002f17000001a6b0000054350000014cc0000044080000013e4000004f9800000170d000007656000002af900000e7bb0000024db00000d4ac000216806000298cbd000194f5c00038f14500016d0340002a600000018cebb0003689fd0002c32b5000654b0e00022212a0004f5c540001f93050005a57ac000240347000836dfb00044928c001083b1b000390a6a000e807b7000610e19000608e830004894ff0008528dd00040d90c0006179af000458a1c0007d1e830007edcb3000ec0022000603380000b7513700057c50a000ceacc5000634a0d001283e98000bf33de002567e680009b622900205550a001c3e7050019daa900014fbb340023b7db00012ad6e2001a055f7001416c7900217b3340024de9e3003f954b1001bd46dd003118f69001933cf40037283fd001c65cbd004ecb052003742e4300a01ea90002cab18700890012200697893e0059728c6004dfad70007b7a4cf004569ef70059e900c004b9f46f007583d90008885d4f00dbbcf1300673577f00a964ac9005dd472c00bf06665006941b6a0112acb9c00cae840502262ffc300a5e60f601d80358d0151259840108611a500f7df1d3016d4510100dcb837e01093f6c100eec98a7015b5232601afbed39028ad08a201480e09101f44aef90129cb27402340f549014b56f1303271b32e027c3b631064c2163f0208d6bcc05566564600d5d78ea009c3728b009d0ae1300d922a0200893edf8009acca3f008aec41e00be601bd01125b38901884527500c98bab10125d879e00b2d289c01447e24b00beedfba01baa2c4f019147ccd03c52853a013d6d37e031c939b3

theorem early_budget :
    W 1 29 * (FirstCover.bill 1 29 (range 26) (amount 1 29 early) +
      spillS (Event.width 1) 29) ≤ firstPrice 1 29 - 1 := by
  refine (weighted 1 29 early (range 26) _).trans ?_
  decide +kernel

theorem middle_budget :
    W 1 29 * FirstCover.bill 1 29 (Ico 26 36) (amount 1 29 middle) ≤ midPrice 1 29 := by
  rw [← add_zero (FirstCover.bill _ _ _ _)]
  refine (weighted 1 29 middle (Ico 26 36) 0).trans ?_
  decide +kernel

#print axioms early_budget
#print axioms middle_budget

theorem first_bound {R : FirstCover.Rate}
    (h : FirstCover.Quoted 1 29 (range 26) R (amount 1 29 early)) :
    W 1 29 * ((∑ j ∈ range 26, prob 29 (fun a r =>
      deepAt j 1 29 a r ∧ MiddleBand.allowed (MiddleBand.physical 1 29) a r)) + spillS (Event.width 1) 29) ≤
        firstPrice 1 29 :=
  FirstCover.first_row le_rfl (by decide) h
    (early_budget.trans (sub_le_self _ zero_le_one))

theorem middle_bound {R : FirstCover.Rate}
    (h : FirstCover.Quoted 1 29 (Ico 26 36) R (amount 1 29 middle)) :
    W 1 29 * (∑ j ∈ Ico 26 36, prob 29 (fun a r =>
      deepAt j 1 29 a r ∧ MiddleBand.allowed (MiddleBand.physical 1 29) a r)) ≤ midPrice 1 29 :=
  FirstCover.middle_row le_rfl (by decide) h middle_budget

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Compact

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Clipped
open Finset FirstCover SweepMatrix Contacts Batch MiddleBand
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Paths
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def limit (z : Fin 11) := if z.val = 0 then 19 else 13

def fits (t : FirstCover.Timeline) :=
  ∀ z : Fin 11, (t.state z.succ).1.val < limit z

theorem fits_record {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket) (j : ℕ)
    (ok : allowed (MiddleBand.physical k q) a r) : fits (tapeRecord k a r j) := by
  intro z
  change boundaryCount k a r z.succ % 34 < limit z
  rw [Nat.mod_eq_of_lt (boundary_limit k a r ok _),boundary_end]
  unfold following limit
  split
  · exact lt_of_not_ge fun h => ok (.inr (.inl h))
  · exact lt_of_not_ge fun h => ok (.inr (.inr (.inl ⟨_,h⟩)))

theorem fixed_zero {q : ℕ} (P : FirstCover.Plan q) (k : Fin 3) (e j : ℕ)
    (b : Bool) (t : FirstCover.Timeline) (bad : ¬ fits t) :
    FirstCover.fixedValue P k e j b t = 0 := by
  have none (a : Bucket q) (r : Ticket) :
      ¬ ((prefixOK k j a r ∧ MiddleBand.atPeak k false (fourth k q) e a r) ∧
        tapeRecord k a r j = t) := by
    rintro ⟨⟨_,h⟩,eq⟩
    exact bad (eq ▸ fits_record k a r j h.1)
  simp only [FirstCover.fixedValue,none,if_false,avg,sum_const_zero,zero_div]

def clip (z : Fin 11) (x : Entry) : Entry where
  pay i h m := if h.1.val < limit z then x.pay i h m else 0
  pos i h m := by split <;> first | exact x.pos .. | exact le_rfl

def inputs (A : FirstCover.Inputs) : FirstCover.Inputs :=
  {A with x := fun z => clip z (A.x z), y := fun z => clip z (A.y z)}

theorem change (A : FirstCover.Inputs) (j : ℕ) (z : Fin 11) :
    (inputs A).changeAt j z = clip z (A.changeAt j z) := by
  unfold FirstCover.Inputs.changeAt
  split
  · simp [clip,emptyEntry]
  · rfl

theorem cut (z : Fin 11) (x : Entry) (k : Fin 3) (p e : ℕ) (b : Bool)
    (i h : FirstState) (m : Fin 15) :
    (clip z x).cut k z p e b i h m =
      if h.1.val < limit z then x.cut k z p e b i h m else 0 := by
  by_cases ok : h.1.val < limit z <;> simp [Entry.cut,clip,ok]

theorem path (A : FirstCover.Inputs) (k : Fin 3) (q j p e : ℕ) (t : FirstCover.Timeline) :
    pathBill k q ((inputs A).pieces k j p e) true
      (fun i => A.guard (decide (4 ≤ i.2.val)) i.1) A.normal t =
      if fits t then pathBill k q (A.pieces k j p e) true
        (fun i => A.guard (decide (4 ≤ i.2.val)) i.1) A.normal t else 0 := by
  let B := A.pieces k j p e
  let L := (inputs A).pieces k j p e
  let x := plainAt B t.state t.arrivals
  let y := FirstCover.changeAt B t.state t.arrivals
  let X := plainAt L t.state t.arrivals
  let Y := FirstCover.changeAt L t.state t.arrivals
  have px (z : Fin 11) : X z = if (t.state z.succ).1.val < limit z then x z else 0 :=
    cut z (A.x z) k p e true _ _ _
  have py (z : Fin 11) : Y z = if (t.state z.succ).1.val < limit z then y z else 0 := by
    change ((inputs A).changeAt j z).cut k z p e true _ _ _ = _
    rw [change,cut]
    rfl
  simp only [pathBill,history_product]
  by_cases ok : fits t
  · have ex : X = x := funext fun z => (px z).trans (if_pos (ok z))
    have ey : Y = y := funext fun z => (py z).trans (if_pos (ok z))
    unfold X L at ex
    unfold Y L at ey
    rw [if_pos ok,ex,ey]
  · obtain ⟨z,hz⟩ := not_forall.mp ok
    have x0 : X z = 0 := (px z).trans (if_neg hz)
    have y0 : Y z = 0 := (py z).trans (if_neg hz)
    have p0 : ∏ i, X i = 0 := prod_eq_zero (mem_univ z) x0
    have s0 : specialSum X Y = 0 :=
      sum_eq_zero fun i _ => prod_eq_zero (mem_univ z) (by simp [x0,y0])
    unfold X L at p0
    unfold X Y L at s0
    rw [if_neg ok,p0,s0]
    ring

def row (r : FirstCover.Rates) (v : Front) (k : Fin 3) (q e j : ℕ) (hj : j < 36) :=
  (inputs (r.inputs v j)).makeRow k j (past (fourth k q) e) e hj

theorem contact {k : Fin 3} {q e j : ℕ} (P : FirstCover.Plan q) (b : Bool)
    (he : e ∈ MiddleBand.endpoints false (fourth k q)) (hj : j < 36)
    {r : FirstCover.Rates} {words : Fin 11 → List Rank.Letter}
    (ok : ∀ z, Rank.realized (words z) (r.law z)) (v : Front)
    (hg : ∀ d c, 0 ≤ r.guard d c)
    (fixed : ∀ t, FirstCover.admissible k q e t →
      FirstCover.fixedValue P k e j b t ≤ firstMass k q (t.state 0) *
        scheduleBill r words v k q e j t) :
    FirstCover.value P k e j b ≤ (row r v k q e j hj).cost k q e := by
  refine built_contact P b he hj (inputs (r.inputs v j)) fun t ht => ?_
  change _ ≤ pathBill k q ((inputs (r.inputs v j)).pieces k j (past (fourth k q) e) e)
    true (fun i => (r.inputs v j).guard (decide (4 ≤ i.2.val)) i.1) (r.inputs v j).normal t
  rw [path]
  split
  · refine (fixed t ht).trans ?_
    unfold scheduleBill
    rw [← factor_initial]
    exact FirstCover.Rates.lower_history ok v k j (past (fourth k q) e) e (firstMass k q)
      (firstMass_nonneg k q) hg t.state t.arrivals
  · next bad => exact (fixed_zero P k e j b t bad).le

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Clipped

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Concrete
open Finset FirstCover SweepMatrix Contacts
open FirstCover.UnionLaw FirstCover.Refresh Contacts.Sieve.Large
open _root_.Short2755.Primary.RootGame.Alias29.Paths
open Uniform2752InteriorBandTariff
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

theorem clipped_quote {k : Fin 3} {q z u d : ℕ} {K : Consts}
    (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d) (hu : 0 < K.weight)
    {J : Finset ℕ} (R : FirstCover.Rate) (limit : ℕ → ℕ → Bool → ℚ)
    (price : ℕ → ℕ → Bool → Tariff) (valid : ∀ j ∈ J, j < 36)
    (complete : ∀ j ∈ J, ∀ s, s < 36 → j < s →
      Sieve.Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true)
    (physical : ∀ e ∈ MiddleBand.endpoints false (fourth k q), ∀ j ∈ J,
      ∀ b, FirstCover.supported k j b →
        (spec (price e j b) (firstPlan q (R e j b)) K z u d).physicalCap k e j b)
    (budget : ∀ e ∈ MiddleBand.endpoints false (fourth k q), ∀ j, ∀ hj : j ∈ J,
      ∀ b, FirstCover.supported k j b →
        (Clipped.row ((price e j b).rates k) (price e j b).initial k q e j
          (valid j hj)).directedCost k q e ≤ limit e j b) :
    FirstCover.Quoted k q J R limit := by
  intro e he j hj b hb
  let p := price e j b
  refine ⟨Clipped.row (p.rates k) p.initial k q e j (valid j hj),?_,budget e he j hj b hb⟩
  exact Clipped.contact _ b he (valid j hj) (p.realized k) p.initial (p.guard0 k)
    (fixed_bound p (firstPlan q (R e j b)) k e j b (valid j hj) vz book K hu
      (complete j hj) (physical e he j hj b hb))

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Concrete

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Clipped
open Finset FirstCover SweepMatrix FirstCover.Rank.Packed
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

theorem matrix_eq (z : Fin 11) (x : Entry) (p e : ℕ) (hp : p ≤ e) (up : Bool) :
    matrix ((clip z x).layer 1 z p e) up = Raw.capRow z (if up then e else p) x := by
  funext i h
  rw [← Entry.layer_sum,Raw.capRow]
  by_cases fit : h.1.val < limit z
  · have fit' : h.1.val < toCount z := fit
    rw [if_pos fit',sum_filter]
    refine sum_congr rfl fun m _ => ?_
    have mono : localCap 1 p z i h m → localCap 1 e z i h m :=
      fun ok hz => (ok hz).trans hp
    rw [cut,if_pos fit]
    cases up
    · by_cases ok : localCap 1 p z i h m
      · simp [Entry.cut,ok,mono ok]
      · simp [Entry.cut,ok]
    · simp [Entry.cut]
  · have fit' : ¬ h.1.val < toCount z := fit
    simp [cut,fit,fit']

def family (a : Raw) (j p e : ℕ) (z : Fin 11) :=
  let A := inputs ((a.tariff.rates 1).inputs a.tariff.initial j)
  (A.pieces 1 j p e z).block

theorem represents (a : Raw) (j p e : ℕ) (hp : p ≤ e) (up : Bool) :
    a.represents j up (if up then e else p) (family a j p e) := by
  intro z
  let r := a.tariff.rates 1
  let v := a.tariff.initial
  constructor
  · exact matrix_eq z ((a.slots j z).ordinary j z) p e hp up
  · change matrix (((inputs (r.inputs v j)).changeAt j z).layer 1 z p e) up = _
    rw [change,matrix_eq z _ p e hp up]
    funext i h
    unfold Raw.capRow
    split
    · exact sum_congr rfl fun m _ => r.retained v j z i h m
    · rfl

theorem price_bound (a : Raw) (j e : ℕ) (hj : j < 36) (v : a.Valid)
    (delta : ℕ) (ok : a.quote j true e ≤ delta +
      if e = 1 then 0 else a.quote j false (past (fourth 1 29) e)) :
    (row (a.tariff.rates 1) a.tariff.initial 1 29 e j hj).directedCost 1 29 e ≤
      (delta : ℚ) / 2^345 := by
  let p := past (fourth 1 29) e
  have hp : p ≤ e := Finset.sup_le fun u hu => ((mem_filter.mp hu).2 : u < e).le
  let A := inputs ((a.tariff.rates 1).inputs a.tariff.initial j)
  refine a.bracket j v (by omega) e p (family a j p e) (represents a j p e hp true)
    (represents a j p e hp false) (A.makeRow 1 j p e hj) ?_ rfl rfl delta ok
  exact A.packed 1 j p e hj

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Clipped

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
open Finset FirstCover FirstCover.Rank.Packed
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 50000
set_option Elab.async false
set_option exponentiation.threshold 1400

def budget (j : ℕ) := if j < 26 then Compact.early else Compact.middle

def Certified (e j : ℕ) (b : Bool) :=
  let a := rates e j b
  a.Valid ∧ a.quote j true e ≤ Compact.units e j b (budget j) +
    if e = 1 then 0 else a.quote j false (past (fourth 1 29) e)

def Delta (e j : ℕ) (b : Bool) :=
  (rates e j b).Valid ∧
  (rates e j b).sharedQuote j true e ≤ Compact.units e j b (budget j) +
    if e = 1 then 0 else (rates e j b).sharedQuote j false (past (fourth 1 29) e)

theorem ofDelta {e j : ℕ} {b : Bool} (h : Delta e j b) : Certified e j b := by
  refine ⟨h.1, ?_⟩
  rw [← Raw.sharedQuote_eq, ← Raw.sharedQuote_eq]
  exact h.2

#print axioms ofDelta

def DateBlock (e lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ j → j < hi → ∀ b, supported 1 j b → Certified e j b

theorem joinDates {e lo m hi : ℕ}
    (l : DateBlock e lo m) (r : DateBlock e m hi) : DateBlock e lo hi := by
  intro j hj hk
  exact if h : j < m then l j hj h else r j (Nat.le_of_not_gt h) hk

#print axioms joinDates

def dateOK (e j : ℕ) (b : Bool) : Bool :=
  @decide (supported 1 j b → Delta e j b)
    (by unfold supported Delta Raw.Valid; infer_instance)
def four (e lo : ℕ) : Bool :=
  (List.finRange 4).all fun k =>
    dateOK e (lo + k.val) false && dateOK e (lo + k.val) true
theorem ofFour {e lo : ℕ} (h : four e lo = true) : DateBlock e lo (lo + 4) := by
  intro j hj hk b hb
  let k : Fin 4 := ⟨j-lo, by omega⟩
  have eq : lo + k.val = j := Nat.add_sub_of_le hj
  unfold four at h
  have pair := List.all_eq_true.mp h k (by simp)
  rw [eq, Bool.and_eq_true] at pair
  have ok : dateOK e j b = true := by
    cases b
    · exact pair.1
    · exact pair.2
  unfold dateOK at ok
  apply ofDelta
  exact (@of_decide_eq_true (supported 1 j b → Delta e j b) (by unfold supported Delta Raw.Valid; infer_instance) ok) hb

#print axioms ofFour

theorem nineBlocks {e : ℕ}
    (a : four e 0 = true) (b : four e 4 = true) (c : four e 8 = true)
    (d : four e 12 = true) (f : four e 16 = true) (g : four e 20 = true)
    (h : four e 24 = true) (i : four e 28 = true) (k : four e 32 = true) :
    DateBlock e 0 36 :=
  joinDates (ofFour a) (joinDates (ofFour b) (joinDates (ofFour c)
    (joinDates (ofFour d) (joinDates (ofFour f) (joinDates (ofFour g)
      (joinDates (ofFour h) (joinDates (ofFour i) (ofFour k))))))))

#print axioms nineBlocks

set_option maxHeartbeats 200000000 in
theorem bucket1 (j : ℕ) (hj : j < 36) (b : Bool) (hb : supported 1 j b) :
    Certified 1 j b := by
  have block : DateBlock 1 0 36 := by
    apply nineBlocks <;> decide +kernel
  exact block j (Nat.zero_le _) hj b hb

#print axioms bucket1

set_option maxHeartbeats 200000000 in
theorem bucket2 (j : ℕ) (hj : j < 36) (b : Bool) (hb : supported 1 j b) :
    Certified 2 j b := by
  have block : DateBlock 2 0 36 := by
    apply nineBlocks <;> decide +kernel
  exact block j (Nat.zero_le _) hj b hb

#print axioms bucket2

set_option maxHeartbeats 200000000 in
theorem bucket3 (j : ℕ) (hj : j < 36) (b : Bool) (hb : supported 1 j b) :
    Certified 3 j b := by
  have block : DateBlock 3 0 36 := by
    apply nineBlocks <;> decide +kernel
  exact block j (Nat.zero_le _) hj b hb

#print axioms bucket3

set_option maxHeartbeats 200000000 in
theorem bucket4 (j : ℕ) (hj : j < 36) (b : Bool) (hb : supported 1 j b) :
    Certified 4 j b := by
  have block : DateBlock 4 0 36 := by
    apply nineBlocks <;> decide +kernel
  exact block j (Nat.zero_le _) hj b hb

#print axioms bucket4

set_option maxHeartbeats 200000000 in
theorem bucket5 (j : ℕ) (hj : j < 36) (b : Bool) (hb : supported 1 j b) :
    Certified 5 j b := by
  have block : DateBlock 5 0 36 := by
    apply nineBlocks <;> decide +kernel
  exact block j (Nat.zero_le _) hj b hb

#print axioms bucket5

set_option maxHeartbeats 200000000 in
theorem bucket8 (j : ℕ) (hj : j < 36) (b : Bool) (hb : supported 1 j b) :
    Certified 8 j b := by
  have block : DateBlock 8 0 36 := by
    apply nineBlocks <;> decide +kernel
  exact block j (Nat.zero_le _) hj b hb

#print axioms bucket8

set_option maxHeartbeats 200000000 in
theorem bucket13 (j : ℕ) (hj : j < 36) (b : Bool) (hb : supported 1 j b) :
    Certified 13 j b := by
  have block : DateBlock 13 0 36 := by
    apply nineBlocks <;> decide +kernel
  exact block j (Nat.zero_le _) hj b hb

#print axioms bucket13

set_option maxHeartbeats 200000000 in
theorem bucket20 (j : ℕ) (hj : j < 36) (b : Bool) (hb : supported 1 j b) :
    Certified 20 j b := by
  have block : DateBlock 20 0 36 := by
    apply nineBlocks <;> decide +kernel
  exact block j (Nat.zero_le _) hj b hb

#print axioms bucket20

set_option maxHeartbeats 200000000 in
theorem bucket33 (j : ℕ) (hj : j < 36) (b : Bool) (hb : supported 1 j b) :
    Certified 33 j b := by
  have block : DateBlock 33 0 36 := by
    apply nineBlocks <;> decide +kernel
  exact block j (Nat.zero_le _) hj b hb

#print axioms bucket33

theorem all (e : ℕ) (he : e ∈ MiddleBand.endpoints false (fourth 1 29))
    (j : ℕ) (hj : j < 36) (b : Bool) (hb : supported 1 j b) :
    Certified e j b := by
  have h : e ∈ ({1,2,3,4,5,8,13,20,33} : Finset ℕ) :=
    (show MiddleBand.endpoints false (fourth 1 29) = ({1,2,3,4,5,8,13,20,33} : Finset ℕ)
      by decide +kernel) ▸ he
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bucket1 j hj b hb
  · exact bucket2 j hj b hb
  · exact bucket3 j hj b hb
  · exact bucket4 j hj b hb
  · exact bucket5 j hj b hb
  · exact bucket8 j hj b hb
  · exact bucket13 j hj b hb
  · exact bucket20 j hj b hb
  · exact bucket33 j hj b hb

def price (e j : ℕ) (b : Bool) := (rates e j b).tariff

theorem budget_bound (e : ℕ) (he : e ∈ MiddleBand.endpoints false (fourth 1 29))
    (j : ℕ) (hj : j < 36) (b : Bool) (hb : supported 1 j b) :
    (Clipped.row ((price e j b).rates 1) (price e j b).initial 1 29 e j hj).directedCost
      1 29 e ≤ Compact.amount 1 29 (budget j) e j b := by
  have cert := all e he j hj b hb
  have scale : Compact.denom 1 29 = 2^345 := by
    unfold Compact.denom Event.width
    norm_num
  rw [Compact.amount,scale]
  exact Clipped.price_bound _ j e hj cert.1 _ cert.2

#print axioms all
#print axioms budget_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
open Finset FirstCover SweepMatrix Contacts
open FirstCover.UnionLaw FirstCover.Refresh Contacts.Sieve.Large
open _root_.Short2755.Primary.RootGame.Alias29.Paths
open Uniform2752InteriorBandTariff
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

open Contacts.Sieve.Small.FirstBooks
open Uniform2752InteriorBandTariffCheck (TK)

theorem wave_valid : Wave.valid 29 Wave.cap29 := Wave.valid29

theorem cyclic_book : Wave.Cyclic.Book 29 Wave.cap29 Q29.u Q29.d :=
  Wave.Cyclic.witnessed Q29.scans_ok

theorem weight_positive : 0 < TK.weight := by decide +kernel

theorem quoted
    {J : Finset ℕ} (R : FirstCover.Rate) (valid : ∀ j ∈ J, j < 36)
    (complete : ∀ j ∈ J, ∀ s, s < 36 → j < s →
      Sieve.Later.Words.complete TK 29
        ((Wave.coverage 29 Wave.cap29 Q29.u Q29.d).getD s 0) = true)
    (physical : ∀ e ∈ MiddleBand.endpoints false (fourth 1 29), ∀ j ∈ J,
      ∀ b, FirstCover.supported 1 j b →
        (Concrete.spec (price e j b) (firstPlan 29 (R e j b)) TK Wave.cap29 Q29.u Q29.d).physicalCap 1 e j b)
    (items : List Compact.Item) (eq : ∀ j ∈ J, budget j = items) :
    FirstCover.Quoted 1 29 J R (Compact.amount 1 29 items) := by
  refine Concrete.clipped_quote wave_valid cyclic_book weight_positive R _ price valid complete physical ?_
  intro e he j hj b hb
  have h := budget_bound e he j (valid j hj) b hb
  rw [eq j hj] at h
  exact h

theorem early_quote (R : FirstCover.Rate)
    (complete : ∀ j ∈ range 26, ∀ s, s < 36 → j < s →
      Sieve.Later.Words.complete TK 29
        ((Wave.coverage 29 Wave.cap29 Q29.u Q29.d).getD s 0) = true)
    (physical : ∀ e ∈ MiddleBand.endpoints false (fourth 1 29), ∀ j ∈ range 26,
      ∀ b, FirstCover.supported 1 j b →
        (Concrete.spec (price e j b) (firstPlan 29 (R e j b)) TK Wave.cap29 Q29.u Q29.d).physicalCap 1 e j b) :
    FirstCover.Quoted 1 29 (range 26) R (Compact.amount 1 29 Compact.early) :=
  quoted R (fun _ hj => (mem_range.mp hj).trans (by decide)) complete physical _
    fun _ hj => if_pos (mem_range.mp hj)

theorem middle_quote (R : FirstCover.Rate)
    (complete : ∀ j ∈ Ico 26 36, ∀ s, s < 36 → j < s →
      Sieve.Later.Words.complete TK 29
        ((Wave.coverage 29 Wave.cap29 Q29.u Q29.d).getD s 0) = true)
    (physical : ∀ e ∈ MiddleBand.endpoints false (fourth 1 29), ∀ j ∈ Ico 26 36,
      ∀ b, FirstCover.supported 1 j b →
        (Concrete.spec (price e j b) (firstPlan 29 (R e j b)) TK Wave.cap29 Q29.u Q29.d).physicalCap 1 e j b) :
    FirstCover.Quoted 1 29 (Ico 26 36) R (Compact.amount 1 29 Compact.middle) :=
  quoted R (fun _ hj => (mem_Ico.mp hj).2) complete physical _
    fun _ hj => if_neg (not_lt.mpr (mem_Ico.mp hj).1)

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
