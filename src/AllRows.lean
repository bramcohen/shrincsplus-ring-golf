import Quadratic
import RootSizePlan
import RootAssembleScan
import TrioBudget
import RepairSplit
namespace Short2755.Primary.RootGame.AllRows
open Windows Credit Coverage Shared RateAudit Grid.Join.CoverageSplit Finset
open Grid.Join.CoverageSplit.RootInactive (both)
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 100000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000

def rows : List (Row × ℚ) := [(tightG,1),(tightH,1011/1000),(tightI,1035/1000),
  (tightJ,1093/1000),(tightK,1222/1000),(tightL,1464/1000),(tightM,1884/1000),
  (tightN,2425/1000),(tightO,3114/1000)]
theorem coverage (w : Row) (h : w ∈ tightTable) : ∃ r, (w,r) ∈ rows := by
  have hm : w ∈ rows.map Prod.fst := h
  obtain ⟨⟨u,r⟩,hr,e⟩ := List.mem_map.mp hm
  subst w
  exact ⟨r,hr⟩

theorem ratios (w : Row) (r : ℚ) (h : (w,r) ∈ rows) :
    1 ≤ r ∧ r * (1428/10000) ≤ RootInactive.room w ∧ r * (10449/10^6) ≤ Gain.limitAt true w ∧
    (∀ i : Fin 31, Cells.weight w i ≤ r * Cells.weight tightG i) ∧
    (∀ i : Fin 53, RootInactive.weight w i ≤ r * RootInactive.weight tightG i) := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
#print axioms ratios
end
end Short2755.Primary.RootGame.AllRows
namespace Short2755.Primary.RootGame.AllRows
open Windows Credit Coverage Shared RateAudit Grid.Join.CoverageSplit Finset
open Grid.Join.CoverageSplit.RootInactive (both)
open _root_.Short2755.Primary.Grid.Join.Measure
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 14000

theorem compare {w : Row} {r : ℚ} (h : (w,r) ∈ rows)
    (g : ℚ → ℚ) (nn : ∀ x, 0 ≤ x → 0 ≤ g x) :
    both w g ≤ r * both tightG g := by
  obtain ⟨_,_,_,ha,hb⟩ := ratios w r h
  unfold both Ledger.total RootInactive.amount
  rw [mul_add,mul_sum,mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro i _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha i) (umean_nonneg fun H =>
      nn _ (umean_nonneg (RootPrice.nn (layer i) H)))
  · apply sum_le_sum
    intro i _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb i) (umean_nonneg fun H =>
      nn _ (umean_nonneg (RootPrice.nn (RootInactive.tier i) H)))

def compatible (z : Row → ℚ) := ∀ w r, (w,r) ∈ rows → z w ≤ r * z tightG

theorem propagate (z : Row → ℚ) (hz : compatible z)
    (hm : both tightG id + z tightG ≤ 1428/10000)
    (hp : both tightG price + z tightG ≤ 10449/10^6) :
    ∀ w ∈ tightTable, Assemble.direct true w (z w) := by
  intro w hw
  obtain ⟨r,h⟩ := coverage w hw
  obtain ⟨hr,cm,cp,_⟩ := ratios w r h
  have nr := zero_le_one.trans hr
  have move (g : ℚ → ℚ) (nn : ∀ x, 0 ≤ x → 0 ≤ g x) :
      both w g + z w ≤ r * (both tightG g + z tightG) := by
    rw [mul_add]
    exact add_le_add (compare h g nn) (hz w r h)
  constructor
  · exact (move id (fun _ a => a)).trans ((mul_le_mul_of_nonneg_left hm nr).trans cm)
  · have nn (x : ℚ) (_ : 0 ≤ x) : 0 ≤ price x := by
      have hd := (repricing .equal).1
      exact add_nonneg (sub_nonneg.mpr (min_le_left _ _)) (div_nonneg (sq_nonneg _) (by positivity))
    exact (move price nn).trans ((mul_le_mul_of_nonneg_left hp nr).trans cp)
#print axioms propagate
end
end Short2755.Primary.RootGame.AllRows
namespace Short2755.Primary.RootGame.AllRows
open Windows Credit Coverage Shared RateAudit Grid.Join.CoverageSplit Finset
open Grid.Join.CoverageSplit.RootInactive (both)
open _root_.Short2755.Primary.Grid.Join.Measure
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def rowMax (f : Row → ℚ) := tightTable.foldr (fun w x => max (f w / RootInactive.room w) x) 0
theorem upper (f : Row → ℚ) (w : Row) (h : w ∈ tightTable) :
    f w ≤ RootInactive.room w * rowMax f := by
  obtain ⟨r,hr⟩ := coverage w h
  obtain ⟨a,b,_⟩ := ratios w r hr
  have pos : 0 < RootInactive.room w := lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le a) (by norm_num)) b
  rw [mul_comm,←div_le_iff₀ pos]
  suffices ∀ l : List Row, w ∈ l → f w / RootInactive.room w ≤
      l.foldr (fun u x => max (f u / RootInactive.room u) x) 0 from this tightTable h
  intro l
  induction l with
  | nil => simp
  | cons u us ih =>
    intro m
    rw [List.foldr_cons]
    rcases List.mem_cons.mp m with rfl|t
    · exact le_max_left _ _
    · exact (ih t).trans (le_max_right _ _)

def envelope (z : Row → ℚ) :=
  (∑ i, rowMax (fun w => Cells.weight w i) * umean (Ledger.Hist i) (Ledger.obs i)) +
  (∑ j, rowMax (fun w => RootInactive.weight w j) * umean (RootInactive.Hs j) (RootInactive.obs j)) + rowMax z
theorem means (z : Row → ℚ) (hm : envelope z ≤ 1) (w : Row) (hw : w ∈ tightTable) :
    both w id + z w ≤ RootInactive.room w := by
  obtain ⟨r,hr⟩ := coverage w hw
  obtain ⟨a,b,_⟩ := ratios w r hr
  have pos : 0 ≤ RootInactive.room w := (mul_nonneg (zero_le_one.trans a) (by norm_num)).trans b
  apply le_trans _ (mul_le_of_le_one_right pos hm)
  unfold envelope both Ledger.total RootInactive.amount
  rw [mul_add,mul_add,mul_sum,mul_sum]
  apply add_le_add _ (upper z w hw)
  apply add_le_add
  · apply sum_le_sum
    intro i _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (upper (fun u => Cells.weight u i) w hw) (umean_nonneg fun H =>
      umean_nonneg (RootPrice.nn (layer i) H))
  · apply sum_le_sum
    intro j _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (upper (fun u => RootInactive.weight u j) w hw) (umean_nonneg fun H =>
      umean_nonneg (RootPrice.nn (RootInactive.tier j) H))

theorem viaEnvelope (z : Row → ℚ) (hz : compatible z)
    (hm : envelope z ≤ 1) (hp : both tightG price + z tightG ≤ 10449/10^6) :
    ∀ w ∈ tightTable, Assemble.direct true w (z w) := by
  intro w hw
  obtain ⟨r,h⟩ := coverage w hw
  obtain ⟨hr,_,cp,_⟩ := ratios w r h
  have nn (x : ℚ) (_ : 0 ≤ x) : 0 ≤ price x := by
    have hd := (repricing .equal).1
    exact add_nonneg (sub_nonneg.mpr (min_le_left _ _)) (div_nonneg (sq_nonneg _) (by positivity))
  refine ⟨means z hm w hw,?_⟩
  apply (add_le_add (compare h price nn) (hz w r h)).trans
  rw [←mul_add]
  exact (mul_le_mul_of_nonneg_left hp (zero_le_one.trans hr)).trans cp
#print axioms viaEnvelope
end
end Short2755.Primary.RootGame.AllRows
namespace Short2755.Primary.RootGame.AllRows
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 5000

def pay {A : Type} (g : A → ℚ) : Option A → ℚ
  | none => 0
  | some a => g a

variable {D J : Type} [Fintype J] [DecidableEq J]
def takeBatch (pick : D → Option (J × Choice)) :
    (n : ℕ) → (c : J → ℕ) → Body c → (Fin n → D) → Option (Sample J)
  | 0,c,H,_ => some (record c H)
  | n+1,c,H,t => match pick (t 0) with
    | none => none
    | some (j,x) => takeBatch pick n (tick c j) (CountCert.insertAt c j H x) (fun i => t i.succ)

omit [Fintype J] in
theorem execute [Fintype D] [Nonempty D] (pick : D → Option (J × Choice))
    (step : (J → Choice → ℚ) → ℚ)
    (hs : ∀ f, step f = umean D (fun d => pay (Function.uncurry f) (pick d)))
    (g : Sample J → ℚ) (n : ℕ) (c : J → ℕ) (H : Body c) :
    umean (Fin n → D) (fun t => pay g (takeBatch pick n c H t)) = CountCert.batch step g n c H := by
  induction n generalizing c with
  | zero => simp only [takeBatch,pay,umean_const,CountCert.batch]
  | succ n ih =>
    rw [←umean_equiv (Fin.consEquiv (fun _ : Fin (n+1) => D)),umean_prod,CountCert.batch,hs]
    apply umean_congr
    intro d
    simp only [takeBatch,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ]
    cases pick d with
    | none => simp only [pay,umean_const]
    | some a => exact ih _ _

attribute [local irreducible] Offer.pick Offer.failed acceptSplit
def takeOne (F : Frozen) : (n : ℕ) → Offer.State → (Fin n → Digest) → Option (P × Choice)
  | 0,_,_ => none
  | n+1,s,t => match Offer.pick F s (t 0) with
    | none => takeOne F n (Offer.failed F s (t 0)) (fun i => t i.succ)
    | some a => some (locate (acceptSplit a).1, RootInput.unpack
        (Offer.owners (Offer.position (acceptSplit a).1)) (acceptSplit a).2)

theorem one (F : Frozen) (f : P → Choice → ℚ) (n : ℕ) (s : Offer.State) (t : Fin n → Digest) :
    Offer.loop (Offer.pick F) acceptSplit (Offer.failed F) (fun _ => received f) n s t =
      pay (Function.uncurry f) (takeOne F n s t) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Offer.loop,takeOne]
    cases Offer.pick F s (t 0) with
    | none => exact ih _ _
    | some a => rfl

theorem step (F : Frozen) (n : ℕ) (f : P → Choice → ℚ) :
    CountCert.play F f n = umean (Fin n → Digest) (fun t =>
      pay (Function.uncurry f) (takeOne F n {} t)) := umean_congr (one F f n {})
#print axioms execute
#print axioms step
end
end Short2755.Primary.RootGame.AllRows
namespace Short2755.Primary.RootGame.AllRows
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
set_option exponentiation.threshold 5000
variable {K : Type} [Fintype K]

def prior (ν : Law K) (D : Type) [Fintype D] [Nonempty D] : Law (K × D) :=
  Assemble.extend ν (fun _ => push (id : D → D))

theorem priorEv (ν : Law K) (D : Type) [Fintype D] [Nonempty D] (f : K × D → ℚ) :
    (prior ν D).ev f = ν.ev (fun k => umean D (fun t => f (k,t))) := by
  unfold prior Law.ev
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  simp only [Assemble.extend,mul_assoc,←mul_sum]
  exact congrArg (ν.wt k * ·) (pushEv id (fun t => f (k,t)))

abbrev Draws (w : Row) := Fin (2^40+w.cap) → Fin (2^26) → Digest
abbrev State (K : Type) (w : Row) := K × Draws w
variable (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k)) (w : Row)
def outcome (s : State K w) : Option (Sample P) :=
  takeBatch (takeOne (F s.1) (2^26) {}) (2^40+w.cap) (fun _ => 0) default s.2

def event (s : State K w) := pay (fun _ => 1) (outcome F w s)
def readout (s : State K w) : K × Sample P :=
  (s.1,(outcome F w s).getD (record (fun _ => 0) default))

theorem unconditioned (g : K × Sample P → ℚ) :
    (prior ν (Draws w)).ev (fun s => event F w s * g (readout F w s)) =
    CountCert.run (CountCert.scans ν bad F o) w g := by
  rw [priorEv,CountCert.run]
  apply congrArg ν.ev
  funext k
  refine Eq.trans ?_ (execute (takeOne (F k) (2^26) {}) ((CountCert.scans ν bad F o).step k)
    (step (F k) _) (fun r => g (k,r)) _ _ _)
  apply umean_congr
  intro t
  change event F w (k,t) * g (readout F w (k,t)) = pay (fun r => g (k,r)) (outcome F w (k,t))
  unfold event readout
  cases outcome F w (k,t) <;> simp [pay]

theorem mass :
    (prior ν (Draws w)).ev (event F w) = CountCert.run (CountCert.scans ν bad F o) w (fun _ => 1) := by
  simpa only [mul_one] using unconditioned ν bad F o w (fun _ => 1)
include o in
theorem positive : 0 < (prior ν (Draws w)).ev (event F w) := by
  rw [mass ν bad F o,CountCert.probability]
  exact CountCert.positive ν bad F o w

omit [Fintype K] in
theorem nn (s : State K w) : 0 ≤ event F w s := by
  unfold event
  cases outcome F w s <;> simp [pay]

def successful := CountCert.posterior (prior ν (Draws w)) (event F w) (nn F w) (positive ν bad F o w)
theorem marginal : Assemble.scanMarginal (CountCert.scans ν bad F o) w
    (successful ν bad F o w) (readout F w) := by
  intro g
  rw [successful,CountCert.posteriorEv,unconditioned ν bad F o w,mass ν bad F o]
#print axioms marginal
end
end Short2755.Primary.RootGame.AllRows
namespace Short2755.Primary.RootGame.AllRows
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit FitsCert
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open Grid.Join.CoverageSplit.RootInactive (both)
open Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert (three cell)
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000

structure Targets (z : Row → ℚ) : Prop where
  pos : ∀ w ∈ tightTable, 0 ≤ z w
  num : ∀ w ∈ tightTable, Assemble.direct true w (z w)

variable {K I : Type} [Fintype K] [Fintype I]
def project (F : K → Frozen) (w : Row) (x : State K w × I) := readout F w x.1
theorem extended (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k))
    (w : Row) (κ : State K w → Law I) :
    Assemble.scanMarginal (CountCert.scans ν bad F o) w
      (Assemble.extend (successful ν bad F o w) κ) (project F w) := by
  intro g
  exact (Assemble.fst (successful ν bad F o w) κ (fun s => g (readout F w s))).trans
    (marginal ν bad F o w g)

theorem finish (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (z : Row → ℚ) (h : Targets z)
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
        (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k))
        (κ : State K w → Law I) (a : Trial (State K w × I) q) (other b : State K w × I → ℚ),
        a.tape.toLaw = Assemble.extend (successful ν bad F o w) κ ∧
        Assemble.Remaining a p w (z w) (Assemble.pull (score (layout ν bad)) (project F w)) other b) :
    p ≤ q * (Gain.goal true/2^127) := by
  apply Assemble.scanFinish true q lo hi p z h.pos h.num
  intro w hw l u
  obtain ⟨K,I,fk,fi,ν,bad,F,o,κ,a,other,b,e,r⟩ := game w hw l u
  refine ⟨K,State K w × I,fk,inferInstance,ν,bad,F,o,a,project F w,other,b,?_,r⟩
  rw [e]
  exact extended ν bad F o w κ

#print axioms extended
#print axioms finish
end
end Short2755.Primary.RootGame.AllRows
namespace Short2755.Primary.RootGame.AllRows
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit
open Grid.Join.CoverageSplit.RootInactive (both)
open Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert (three cell)
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
def diag (i : Fin 31) := TrioCross.amount i (Trio.diagCost i)
def cross (i : Fin 31) := TrioCross.amount i (TrioCross.mixed i)
def omitted (i : Fin 31) := TrioCross.amount i (TrioCross.lost i)
def sum3 (f : Fin 31 → ℚ) := f 6 + f 7 + f 8
def rest (z : Row → ℚ) := both tightG price - three price + z tightG
theorem trio : three price ≤ sum3 diag + sum3 cross + sum3 omitted := by
  apply (add_le_add (add_le_add (TrioCross.fullCharge 6 rfl)
    (TrioCross.fullCharge 7 rfl)) (TrioCross.fullCharge 8 rfl)).trans
  unfold sum3 diag cross omitted
  exact le_of_eq (by ac_rfl)
theorem combined (z : Row → ℚ)
    (pos : ∀ w ∈ tightTable, 0 ≤ z w) (hz : compatible z)
    (hm : envelope z ≤ 1)
    (pay : rest z + (sum3 diag + sum3 cross + sum3 omitted) ≤ 10449/10^6) :
    Targets z := by
  refine ⟨pos,viaEnvelope z hz hm ?_⟩
  apply le_trans _ pay
  rw [show both tightG price + z tightG = rest z + three price by unfold rest; abel]
  exact add_le_add le_rfl trio
#print axioms combined
end
end Short2755.Primary.RootGame.AllRows

namespace Short2755.Primary.RootGame.AllRows
open Windows Credit Coverage Shared RateAudit Grid.Join.CoverageSplit
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000

def late (i : Fin 31) := TrioCross.amount i (TrioRepair.late i)
def earlier (i : Fin 31) := TrioCross.amount i (TrioRepair.firstPart i)
theorem repairSum : sum3 omitted = sum3 late + sum3 earlier := by
  unfold sum3 omitted late earlier
  rw [TrioRepair.splitAmount,TrioRepair.splitAmount,TrioRepair.splitAmount]
  ac_rfl

theorem threeDiagonals (a : Trio.Contact16) (b : Trio.Contact17) (c : Trio.Contact18) :
    sum3 diag ≤ 1933/10^6 := by
  apply (add_le_add (add_le_add (Trio.budget16 a) (Trio.budget17 b)) (Trio.budget18 c)).trans
  norm_num

theorem fromContacts (z : Row → ℚ)
    (pos : ∀ w ∈ tightTable, 0 ≤ z w) (hz : compatible z)
    (hm : envelope z ≤ 1)
    (a : Trio.Contact16) (b : Trio.Contact17) (c : Trio.Contact18)
    (remaining : rest z + sum3 cross + (sum3 late + sum3 earlier) ≤ 8516/10^6) :
    Targets z := by
  apply combined z pos hz hm
  rw [repairSum]
  have add (x y u v : ℚ) (hs : x + u + v ≤ 8516/10^6) (hd : y ≤ 1933/10^6) :
      x + (y + u + v) ≤ 10449/10^6 := by linarith
  exact add _ _ _ _ remaining (threeDiagonals a b c)
#print axioms fromContacts
end
end Short2755.Primary.RootGame.AllRows

namespace Short2755.Primary.RootGame.AllRows
open Windows Credit Coverage Shared RateAudit Grid.Join.CoverageSplit Finset
open Grid.Join.CoverageSplit.RootInactive (both)
open Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert (three cell)
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def cheap (i : Fin 31) := TrioCross.amount i (RepairPrice.cheaper i)
theorem priced (i : Fin 31) (h : layer i = 0) :
    cell i price ≤ diag i + cross i + cheap i := RepairPrice.improved i h

theorem contactsCheap (z : Row → ℚ)
    (pos : ∀ w ∈ tightTable, 0 ≤ z w) (hz : compatible z)
    (hm : envelope z ≤ 1)
    (a : Trio.Contact16) (b : Trio.Contact17) (c : Trio.Contact18)
    (remaining : rest z + sum3 cross + sum3 cheap ≤ 8516/10^6) :
    Targets z := by
  have est : three price ≤ sum3 diag + sum3 cross + sum3 cheap := by
    apply (add_le_add (add_le_add (priced 6 rfl) (priced 7 rfl)) (priced 8 rfl)).trans
    unfold sum3
    exact le_of_eq (by ac_rfl)
  refine ⟨pos,viaEnvelope z hz hm ?_⟩
  unfold rest at remaining
  linarith only [remaining,est,threeDiagonals a b c]

def range13 : Finset (Fin 31) := univ.filter (fun i => i.val < 13)
theorem range13width : ∀ i ∈ range13, layer i = 0 ∧ load i = i.val+10 := by decide +kernel
def outside (s : Finset (Fin 31)) (z : Row → ℚ) :=
  both tightG price + z tightG - ∑ i ∈ s, cell i price

theorem flexible (s : Finset (Fin 31)) (h : ∀ i ∈ s, layer i = 0)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w) (hz : compatible z)
    (hm : envelope z ≤ 1)
    (pool : outside s z + (∑ i ∈ s, diag i) + (∑ i ∈ s, cross i) + (∑ i ∈ s, cheap i) ≤ 10449/10^6) :
    Targets z := by
  refine ⟨pos,viaEnvelope z hz hm ?_⟩
  have add (x y u v t : ℚ) (a : y ≤ u + v + t) (b : x-y+u+v+t ≤ 10449/10^6) :
      x ≤ 10449/10^6 := by linarith
  have est := sum_le_sum (s:=s) (fun i hi => priced i (h i hi))
  rw [sum_add_distrib,sum_add_distrib] at est
  exact add _ _ _ _ _ est pool

theorem thirteen (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w) (hz : compatible z)
    (hm : envelope z ≤ 1)
    (pool : outside range13 z + (∑ i ∈ range13, diag i) + (∑ i ∈ range13, cross i) +
      (∑ i ∈ range13, cheap i) ≤ 10449/10^6) : Targets z :=
  flexible range13 (fun i h => (range13width i h).1) z pos hz hm pool

#print axioms contactsCheap
#print axioms thirteen
end
end Short2755.Primary.RootGame.AllRows
