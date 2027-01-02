import Uniform2754TransportBottomDriverOuterServicePrice
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
section
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

def panel := assemble c ss d (fun _ => U)
def response := joined c.fallback c.choice (panel c ss U d)
variable (i : Fin n) (z : Menu.Answer) (es : History sz)
theorem earlier (q : Query) (lt : es.length < i.val) :
    (response c ss U (Function.update d i z)).read es q = (response c ss U d).read es q := by
  have ok : es.length < n := lt.trans i.isLt
  have ne : (⟨es.length,ok⟩ : Fin n) ≠ i := by intro e; exact lt.ne (congrArg Fin.val e)
  simp only [response,joined,panel,assemble,entry]
  split
  · simp only [sb,readout,portion,dif_pos ok,Function.update_of_ne ne]
  rfl
theorem issued (m : Message) :
    (response c ss U (Function.update d i z)).sign es m = (response c ss U d).sign es m := by
  simp only [response,joined,panel,assemble,entry]
  cases h : c.choice es m with
  | none => rfl
  | some p =>
    simp only [sb]
    split_ifs <;> rfl
def snapshot (j : ℕ) : Session sz := (answers c ss d U).state j
theorem short (j : ℕ) : (snapshot c ss U d j).2.length ≤ j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    change ((response c ss U d).plain.next (snapshot c ss U d j) ((answers c ss d U).view j)).2.length ≤ j+1
    generalize snapshot c ss U d j = s at *
    rcases s with ⟨pg,h⟩
    change h.length ≤ j at ih
    cases pg <;> simp only [Service.next,List.length_cons] <;> omega
theorem unaffected (j : ℕ) (le : j ≤ i.val) :
    snapshot c ss U (Function.update d i z) j = snapshot c ss U d j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold snapshot
    rw [Run.next,Run.next]
    have e := ih (by omega)
    unfold snapshot at e
    rw [e]
    apply Run.next_eq
    have len := lt_of_le_of_lt (short c ss U d j) (show j < i.val from le)
    change Run.compatible (response c ss U (Function.update d i z)).plain (response c ss U d).plain
      (snapshot c ss U d j) _ _
    generalize snapshot c ss U d j = s at *
    rcases s with ⟨pg,h⟩
    cases pg with
    | done => trivial
    | ask q _ => exact fun _ => earlier c ss U d i z h q len
    | sign m _ => exact issued c ss U d i z h m
end

section
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

def atQuery (q : Query) : Option Label :=
  let p := locate q
  let a := core c (ss p) p
  if h : ∃ y, a.actual U (ss p).fuel y then
    a.layout.target (a.menus U h.choose h.choose_spec) (addr q)
  else none
def nextLabel (s : Session sz) : Option Label :=
  match s.1 with
  | .ask q _ => if cached q s.2 = none then atQuery c ss U q else none
  | _ => none
def mark (i : Fin n) := nextLabel c ss U (snapshot c ss U d i.val) = some (Menu.label (d i))
def alive (j : ℕ) := flag (∀ i : Fin n, i.val < j → ¬mark c ss U d i)
theorem preservedAt (i : Fin n) (z : Menu.Answer) :
    alive c ss U (Function.update d i z) i.val = alive c ss U d i.val := by
  have e (j : Fin n) (h : j.val < i.val) :
      mark c ss U (Function.update d i z) j ↔ mark c ss U d j := by
    have hne : j ≠ i := by intro eq; subst j;omega
    unfold mark
    rw [unaffected c ss U d i z j.val h.le,Function.update_of_ne hne]
  exact congrArg flag (propext (forall_congr' fun j => forall_congr' fun h => not_congr (e j h)))

theorem targetRate (a : Option Label) :
    (∑ z : Menu.Answer, flag (a = some (Menu.label z))) / (2^256:ℚ) ≤ Menu.m := by
  cases a with
  | none => simpa [flag] using Menu.exact_limits.1
  | some v =>
    simp only [flag,Option.some.injEq,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have e : univ.filter (fun z => v = Menu.label z) = Menu.fiber v := by
      ext i; simp [Menu.fiber,eq_comm]
    rw [e]
    exact Menu.mass_le v
theorem stepDiff (i : Fin n) :
    alive c ss U d i.val - alive c ss U d (i.val+1) =
      alive c ss U d i.val * flag (mark c ss U d i) := by
  let P := fun j => mark c ss U d j
  have eq : (∀ j : Fin n, j.val < i.val+1 → ¬P j) ↔
      (∀ j : Fin n, j.val < i.val → ¬P j) ∧ ¬P i := by
    constructor
    · exact fun h => ⟨fun j hj => h j (by omega),h i (by omega)⟩
    intro h j hj
    by_cases e : j = i
    · exact e.symm ▸ h.2
    exact h.1 j (by omega)
  unfold P at eq
  unfold alive
  rw [eq]
  unfold flag
  split_ifs <;> norm_num <;> tauto
theorem intervalAt (j : ℕ) : 0 ≤ alive c ss U d j ∧ alive c ss U d j ≤ 1 := by
  unfold alive flag
  split <;> decide
theorem oneOutput (i : Fin n) :
    (fair n).ev (fun d => alive c ss U d i.val) -
      (fair n).ev (fun d => alive c ss U d (i.val+1)) ≤
    (fair n).ev (fun d => alive c ss U d i.val * Menu.m) := by
  rw [←Short2755.Primary.RootGame.sub,fair_ev,fair_ev]
  simp only [stepDiff]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [resample i (fun t => alive c ss U t i.val * flag (mark c ss U t i))]
  refine sum_le_sum ?_
  intro t _
  simp only [preservedAt,mark,unaffected c ss U t i _ i.val le_rfl,
    Function.update_self,←mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (targetRate _) (intervalAt c ss U t i.val).1
end

section
section
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

variable (b : Table)
def paid (j : ℕ) := if hj : j < n then price c ss d b U ⟨j,hj⟩ else 0
theorem paid_le (j : ℕ) : paid c ss U d b j ≤ Probe.ceiling := by
  unfold paid
  split
  · unfold price Adaptive.price
    split
    · exact le_rfl
    exact Action.middlePair.ni
  exact Action.middlePair.ni
def stage (n j : ℕ) : Frame (Tape n) where
  alarm t := ∑ k ∈ range j, paid c ss U t b k
  surv t := alive c ss U t j
  interval t := intervalAt c ss U t j
def process (n : ℕ) (x : ℚ) (hx : Menu.c ≤ x) :
    Short2755.Primary.RootGame.Alias29.External.Stopped.History (fair n) x n where
  frame := stage c ss U b n
  initial := by
    simp only [stage,range_zero,sum_empty]
    exact RootGame.const _ _
  clean := by
    simp [stage,alive,flag,RootGame.const]
  step j hj := {
    g := fun t => paid c ss U t b j
    h := fun _ => Menu.m
    hidden := fun t => (paid_le c ss U t b j).trans Menu.exact_limits.2.2.1
    total := fun t => (add_le_add_left (paid_le c ss U t b j) Menu.m).trans
      (Menu.exact_limits.2.2.2.1.trans hx)
    guesses := by
      simp only [stage,sum_range_succ,RootGame.add,add_sub_cancel_left,le_refl]
    outputs := oneOutput c ss U ⟨j,hj⟩ }
theorem both (n : ℕ) (x : ℚ) (hx : Menu.c ≤ x) (lo : floorQ ≤ x) (hi : x ≤ 1) :
    (fair n).ev (fun t => (∑ i, price c ss t b U i) + (1-alive c ss U t n)) ≤ cost x n := by
  apply (process c ss U b n x hx).pay lo hi
  intro t
  simp only [process,stage]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [paid,dif_pos (Fin.isLt _),le_refl]
end

variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

variable (b : Table)
theorem commuteEv {X Y : Type} [Fintype X] (μ : Law X) (S : Finset Y) (f : X → Y → ℚ) :
    μ.ev (fun i => ∑ y ∈ S, f i y) = ∑ y ∈ S, μ.ev (fun i => f i y) := by
  simp only [Law.ev,mul_sum]
  rw [sum_comm]
theorem recover {X : Type} (S : Finset X) (f g : X → ℚ)
    (h : (∑ i ∈ S, f i) / S.card ≤ (∑ i ∈ S, g i) / S.card) :
    (∑ i ∈ S, f i) ≤ ∑ i ∈ S, g i := by
  rcases S.eq_empty_or_nonempty with e | e
  · simp [e]
  exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (card_pos.mpr e) : (0:ℚ) < S.card)).mp h
def combined : ℚ := loss c ss d b U + (1-alive c ss U d n)
theorem joint_budget (R : Table) (k : Place → Prop) (n : ℕ) (x : ℚ)
    (hx : Menu.c ≤ x) (lo : floorQ ≤ x) (hi : x ≤ 1) :
    let S := accepted R c ss k
    (∑ U ∈ S, (fair n).ev (fun d => combined c ss U d b)) ≤ S.card * cost x n := by
  let S := accepted R c ss k
  dsimp only
  rw [←commuteEv]
  let f := fun (d : Tape n) (U : Table) => (∑ i, price c ss d b U i) + (1-alive c ss U d n)
  refine le_trans (b := (fair n).ev (fun d => ∑ U ∈ S, f d U)) (RootGame.mono _ ?_) ?_
  · intro t
    simp only [combined,f,sum_add_distrib]
    exact add_le_add_left (recover S (loss c ss t b) (fun U => ∑ i, price c ss t b U i)
      (charge R c ss t b k)) _
  rw [commuteEv]
  refine le_trans (sum_le_sum (g := fun _ => cost x n) (fun U _ => both c ss U b n x hx lo hi)) ?_
  rw [sum_const,nsmul_eq_mul]
end

abbrev Mask := Place → Prop
variable (mask : Table → Table → Mask) (f : Table → ℚ)
def chunk (R : Table) (k : Mask) := sliceGood (surroundings R) (mask R) k
theorem partition {X Y : Type} [DecidableEq X] [DecidableEq Y] (s : Finset X) (m : X → Y) (g : X → ℚ)
    (cap : ℚ) (each : ∀ k, let a := s.filter (fun i => m i = k)
      (∑ i ∈ a, g i) ≤ a.card * cap) : (∑ i ∈ s, g i) ≤ cap * s.card := by
  apply sum_classes _ (fun a => ∃ k, a = s.filter (fun i => m i = k))
  · intro i
    constructor
    · intro h; exact ⟨_,⟨m i,rfl⟩,mem_filter.mpr ⟨h,rfl⟩⟩
    rintro ⟨_,⟨k,rfl⟩,h⟩; exact (mem_filter.mp h).1
  · rintro _ ⟨k,rfl⟩ _ ⟨j,rfl⟩ i h g
    rw [(mem_filter.mp h).2.symm.trans (mem_filter.mp g).2]
  rintro _ ⟨k,rfl⟩
  rw [mul_comm]
  exact each k
theorem total (cap : ℚ) (each : ∀ R k, let S := chunk mask R k
    (∑ U ∈ S, f U) ≤ S.card * cap) : (counting Table).ev f ≤ cap := by
  have h : (∑ U ∈ univ.filter (fun _ : Table => True), f U) ≤
      cap * (univ.filter (fun _ : Table => True)).card := by
    apply exterior_bound
    intro R
    simp only [filter_true]
    exact partition (surroundings R) (mask R) f cap (each R)
  simp only [filter_true,card_univ] at h
  rw [counting_ev]
  exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr h
variable (n : ℕ)
def Covered : Prop := ∀ R k, (∀ U ∈ chunk mask R k, f U ≤ 0) ∨
  ∃ (sz : Sizes) (c : Common sz) (ss : Place → Spec sz) (b : Table),
    (∀ U ∈ surroundings R, actualMask c ss U = k ↔ mask R U = k) ∧
    ∀ U ∈ chunk mask R k, f U ≤ (fair n).ev (fun d => combined c ss U d b)
theorem global_bound (x : ℚ) (hx : Menu.c ≤ x) (lo : floorQ ≤ x) (hi : x ≤ 1)
    (nn : 0 ≤ cost x n) (ok : Covered mask f n) :
    (counting Table).ev f ≤ cost x n := by
  apply total mask
  intro R k
  rcases ok R k with idle | ⟨sz,c,ss,b,active,cover⟩
  · exact (sum_nonpos idle).trans (mul_nonneg (Nat.cast_nonneg _) nn)
  have he : accepted R c ss k = chunk mask R k := by
    ext U
    simp only [accepted,chunk,sliceGood,mem_filter]
    exact and_congr_right (active U)
  have h := joint_budget c ss b R k n x hx lo hi
  dsimp only at h
  rw [he] at h
  exact (sum_le_sum cover).trans h
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
