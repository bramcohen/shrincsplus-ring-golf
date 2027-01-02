import Uniform2754TransportBottomDriverOuterServiceNormalized
namespace Uniform2754.Compiler.Tape
noncomputable section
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
set_option maxRecDepth 900
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency true
namespace Services
variable {sz : Sizes} {D K A : Type} {n : ℕ}
variable {U T : Table} {p : Place} {m : Width}
theorem portion_same {B : Type} (a : Owner m → Accepted) (u : Setup (Owner m) A)
    (v : Setup (Owner m) B) (eq : agreesAt p U T)
    (s : Service sz (Owner m × Coord)) (d : Tape n) :
    portion m p a u U s d = portion m p a v T s d := by
  unfold portion
  congr 1
  funext es q
  dsimp only
  split
  · split
    · exact congrArg some (resolver_equal m a u v eq _ _ _)
    rfl
  rfl
end Services

namespace Services
variable {sz : Sizes} {D K A : Type} {n : ℕ}
variable {U T : Table} {p : Place} {m : Width}
theorem install_equal {B : Type} (a : Owner m → Accepted) (u : Setup (Owner m) A)
    (v : Setup (Owner m) B) (eq : agreesAt p U T) (s : Service sz (Owner m × Coord)) :
    let w := physicalLayout m p
    install w a u (physicalDraw w a u U) s = install w a v (physicalDraw w a v T) s := by
  intro w
  unfold install
  congr 1
  funext es q y
  exact resolver_equal m a u v eq _ _ _
theorem tests_equal {B : Type} (a : Owner m → Accepted) (u : Setup (Owner m) A)
    (v : Setup (Owner m) B) (eq : agreesAt p U T) (s : Service sz (Owner m × Coord))
    (t : Raw sz Bool) (d : Tape n) (j : ℕ) :
    let w := physicalLayout m p
    action w a u (physicalDraw w a u U) s t (gate w) d j =
      action w a v (physicalDraw w a v T) s t (gate w) d j := by
  intro w
  unfold action
  rw [install_equal a u v eq]
end Services
end Joint
end Outer
end
noncomputable section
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
set_option maxRecDepth 1300
namespace Services
variable {sz : Sizes} {D K A : Type} {n : ℕ}
variable {U T : Table} {p : Place}
theorem cfg_sync (z : Config) {y : z.Outcome} (u : z.actual U z.fuel y) (v : z.actual T z.fuel y)
    (ext : ∀ k, ¬LocalKey k → U k = T k)
    (me : z.menus U y u = z.menus T y v) : z.cfg U y u = z.cfg T y v := by
  let toCode (e : Table) (a : Owner z.m → Accepted) := z.setup (evidence z.policy e) y
    (fun i => (QueueSite.marks a i).excluded)
  exact (congrArg (toCode U) me).trans
    (congrArg (fun x => z.setup x y (fun i => (QueueSite.marks (z.menus T y v) i).excluded)) (known_evidence z.policy U T ext))
end Services
end Joint
end Outer
end
noncomputable section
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
variable {sz : Sizes} {D K A : Type} {n : ℕ}
variable {U T : Table} {p : Place}
def localPart (z : Config) (d : Tape n) (T : Table) (y : z.Outcome) (h : z.actual T z.fuel y) :=
  portion z.m z.pos (z.menus T y h) (z.study T y h) T (z.cfg T y h).1 d
theorem sync (z : Config) (d : Tape n) {y : z.Outcome} (u : z.actual U z.fuel y) (v : z.actual T z.fuel y)
    (eq : agreesAt z.pos U T) (ext : ∀ k, ¬LocalKey k → U k = T k) :
    localPart z d U y u = localPart z d T y v := by
  have me : z.menus U y u = z.menus T y v := menus_same eq ext u v
  have ce := cfg_sync z u v ext me
  have transfer {B : Type} (a b : Owner z.m → Accepted) (g f : Service z.sz (Owner z.m × Coord))
      (l j : Setup (Owner z.m) B) (e : a = b) (s : g = f) :
      portion z.m z.pos a l U g d = portion z.m z.pos b j T f d := by
    subst b f
    exact portion_same _ _ _ eq _ _
  exact transfer (z.menus U y u) (z.menus T y v) (z.cfg U y u).1 (z.cfg T y v).1 (z.study U y u) (z.study T y v) me (congrArg Prod.fst ce)
end Services
namespace Services
variable {sz : Sizes} {D K A : Type} {n : ℕ}
variable {U T : Table} {p : Place}
variable (c : Common sz) (s : Spec sz) (d : Tape n)
theorem entry_same (eq : agreesAt p U T)
    (ext : ∀ k, ¬LocalKey k → U k = T k)
    (same : ∀ y, (core c s p).actual U s.fuel y ↔ (core c s p).actual T s.fuel y) :
    entry c s p U d = entry c s p T d := by
  by_cases h : ∃ y, (core c s p).actual U s.fuel y
  · obtain ⟨y,hy⟩ := h
    have ht := (same y).mp hy
    rw [recorded c s p U d y hy,recorded c s p T d y ht]
    exact congrArg some (sync (core c s p) d hy ht eq ext)
  have h' := mt (exists_congr same).mpr h
  rw [entry,entry,dif_neg h,dif_neg h']
end Services

end Joint
end Outer
end
noncomputable section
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
variable {sz : Sizes} {D K A : Type} {n : ℕ}
variable (R : Table) (c : Common sz) (ss : Place → Spec sz) (k : Place → Prop) (d : Tape n)
def answers (U : Table) := commonRun c ss d (fun _ => U)
theorem equivalent (r : Place → Table) (hr : ∀ p l, ¬LocalKey l → r p l = R l) :
    answers c ss d (readAll r) = commonRun c ss d r := by
  have e : assemble c ss d (fun _ => readAll r) = assemble c ss d r := by
    funext p
    exact entry_same c (ss p) d (read_local r p)
      (fun l hl => (hr (owner l) l hl).trans (hr p l hl).symm)
      (fun y => actual_iff R r hr _ p _ _ _ y)
  exact congrArg (fun parts => (joined c.fallback c.choice parts).driver c.tree) e
theorem trace_mean (f : Run → ℚ) :
    (∑ T ∈ accepted R c ss k, f (answers c ss d T)) / (accepted R c ss k).card =
    (∑ r ∈ rows R c ss k, f (commonRun c ss d r)) / (rows R c ss k).card := by
  refine (physical R c ss k (fun U => f (answers c ss d U))).trans ?_
  apply congrArg (fun x : ℚ => x / (rows R c ss k).card)
  apply sum_congr rfl
  intro r hr
  simp only [rows,band,mem_filter,surroundings_mem] at hr
  exact congrArg f (equivalent R c ss d r hr.2)
end Services
end Joint
end Outer
end
noncomputable section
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
set_option maxRecDepth 1000
namespace Services
variable {U T : Table} {n : ℕ} (d : Tape n) (c : Config)
    (eq : agreesAt c.pos U T) (ext : ∀ k, ¬LocalKey k → U k = T k)
    (y : c.Outcome) (hu : c.actual U c.fuel y) (ht : c.actual T c.fuel y)
include eq ext
theorem tested_equal (i : Fin n) :
    c.tests d U y hu (physicalDraw c.layout (c.menus U y hu) (c.study U y hu) U) i =
    c.tests d T y ht (physicalDraw c.layout (c.menus T y ht) (c.study T y ht) T) i := by
  have me : c.menus U y hu = c.menus T y ht := menus_same eq ext hu ht
  have ce := cfg_sync c hu ht ext me
  let act (a : Owner c.m → Accepted) (z : Setup (Owner c.m) QueueSite.Layout.Tape)
      (r : Service c.sz (Owner c.m × Coord) × PublicKey) (V : Table) :=
    action c.layout a z (physicalDraw c.layout a z V) r.1
      (compile c.pg c.adv c.tp r.2) (gate c.layout) d i.val
  refine (congrArg (fun a => act a (c.study U y hu) (c.cfg U y hu) U) me).trans ?_
  refine (congrArg (fun r => act (c.menus T y ht) (c.study U y hu) r U) ce).trans ?_
  exact tests_equal (c.menus T y ht) (c.study U y hu) (c.study T y ht) eq (c.cfg T y ht).1 (compile c.pg c.adv c.tp (c.cfg T y ht).2) d i.val
include hu ht in
theorem guess_equal :
    c.guesses d U = c.guesses d T := by
  have me : c.menus U y hu = c.menus T y ht := menus_same eq ext hu ht
  have test := funext (tested_equal d c eq ext y hu ht)
  refine (c.guess_eq d U y hu).trans (Eq.trans ?_ (c.guess_eq d T y ht).symm)
  exact congrArg₂ (fun (a : Owner c.m → Accepted) (q : Fin n → Action (Owner c.m × Coord)) =>
    Action.hits c.layout (fun j => (QueueSite.marks a j).excluded) (dummy c.m) q
      (fun j => let i := QueueSite.marks a j; i.a.val i.d i.a.selected)) me test
end Services
end Joint
end Outer
end
noncomputable section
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
variable {U T : Table} {n : ℕ} (d : Tape n) (c : Config)
    (eq : agreesAt c.pos U T) (ext : ∀ k, ¬LocalKey k → U k = T k)
    (same : ∀ y, c.actual U c.fuel y ↔ c.actual T c.fuel y)
include eq ext same
theorem moves (i : Fin n) (a : ℕ) (h : Adaptive.probe d c U i a) : Adaptive.probe d c T i a := by
  obtain ⟨y,hu,h⟩ := h
  have ht := (same y).mp hu
  refine ⟨y,ht,?_⟩
  have me : c.menus U y hu = c.menus T y ht := menus_same eq ext hu ht
  have he := tested_equal d c eq ext y hu ht i
  let cost (v : Owner c.m → Accepted) (act : Action (Owner c.m × Coord)) :=
    let x := fun j => let s := QueueSite.marks v j; s.a.val s.d s.a.selected
    Action.live c.layout (fun j => (QueueSite.marks v j).excluded) act x ∧ (act.view x).2 = a
  exact (congrArg₂ cost me he).mp h
theorem probe_eq (i : Fin n) (a : ℕ) :
    Adaptive.probe d c U i a ↔ Adaptive.probe d c T i a :=
  ⟨moves d c eq ext same i a,
    moves d c (fun k h => (eq k h).symm) (fun k h => (ext k h).symm) (fun y => (same y).symm) i a⟩
theorem active_eq :
    (U ∈ c.good ∧ 1 ≤ c.guesses d U) ↔ (T ∈ c.good ∧ 1 ≤ c.guesses d T) := by
  have a : U ∈ c.good ↔ T ∈ c.good := by
    simp only [Config.good,successes,mem_filter,mem_univ,true_and]
    exact exists_congr same
  rw [←a]
  apply and_congr_right
  intro hs
  simp only [Config.good,successes,mem_filter,mem_univ,true_and] at hs
  obtain ⟨y,h⟩ := hs
  rw [guess_equal d c eq ext y h ((same y).mp h)]
theorem request_eq (i : Fin n) :
    (U ∈ c.good ∧ ∃ a, Adaptive.probe d c U i a) ↔ (T ∈ c.good ∧ ∃ a, Adaptive.probe d c T i a) := by
  apply and_congr
  · simp only [Config.good,successes,mem_filter,mem_univ,true_and]
    exact exists_congr same
  exact exists_congr (probe_eq d c eq ext same i)
end Services
namespace Services
variable {sz : Sizes} {n : ℕ} (R : Table) (c : Common sz) (ss : Place → Spec sz)
    (d : Tape n) (b : Table) (r : Place → Table)
    (hr : ∀ p l, ¬LocalKey l → r p l = R l)
include hr
theorem family_eq (p : Place) :
    Adaptive.frozen (family c ss d) b p (fun _ => readAll r) =
      Adaptive.frozen (family c ss d) b p r := by
  rw [freeze,freeze]
  have e : assemble c ss d (fun _ => readAll r) = assemble c ss d r := by
    funext i
    exact entry_same c (ss i) d (read_local r i)
      (fun l hl => (hr (owner l) l hl).trans (hr i l hl).symm)
      (fun y => actual_iff R r hr _ i _ _ _ y)
  exact congrArg (mounted c (ss p) p) e
theorem transport (P : Config → Table → Prop)
    (law : ∀ (z : Config) U T, agreesAt z.pos U T → (∀ k, ¬LocalKey k → U k = T k) →
      (∀ y, z.actual U z.fuel y ↔ z.actual T z.fuel y) →
      ((U ∈ z.good ∧ P z U) ↔ (T ∈ z.good ∧ P z T))) (p : Place) :
    let y := Adaptive.frozen (family c ss d) b p
    (readAll r ∈ bits c ss p ∧ P (y (fun _ => readAll r)) (readAll r)) ↔
      (r p ∈ bits c ss p ∧ P (y r) (r p)) := by
  dsimp only
  rw [family_eq R c ss d b r hr p]
  exact law (Adaptive.frozen (family c ss d) b p r) (readAll r) (r p) (read_local r p) (fun l hl => (hr (owner l) l hl).trans (hr p l hl).symm)
      (fun y => actual_iff R r hr _ p _ _ _ y)
end Services
end Joint
end Outer
end
noncomputable section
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
variable {sz : Sizes} {n : ℕ} (R : Table) (c : Common sz) (ss : Place → Spec sz)
    (d : Tape n) (b : Table)
def loss (U : Table) := Adaptive.loss (bits c ss) (family c ss d) b d (fun _ => U)
def price (U : Table) (i : Fin n) := Adaptive.price (bits c ss) (family c ss d) b d (fun _ => U) i
variable (r : Place → Table) (hr : ∀ p l, ¬LocalKey l → r p l = R l)
theorem choose_eq {P Q : Prop} [Decidable P] [Decidable Q] (a b : ℚ) (e : P ↔ Q) :
    (if P then a else b) = (if Q then a else b) := by
  by_cases h : P
  · rw [if_pos h,if_pos (e.mp h)]
  rw [if_neg h,if_neg (mt e.mpr h)]
theorem loss_congr {P : Type} [Fintype P] [DecidableEq P] (ok : P → Finset Table)
    (z : P → (P → Table) → Config) (u v : P → Table)
    (he : ∀ p, Adaptive.Contains ok z b d p u ↔ Adaptive.Contains ok z b d p v) :
    Adaptive.loss ok z b d u = Adaptive.loss ok z b d v := by
  unfold Adaptive.loss
  exact choose_eq _ _ (exists_congr he)
theorem price_congr {P : Type} [Fintype P] [DecidableEq P] (ok : P → Finset Table)
    (z : P → (P → Table) → Config) (u v : P → Table) (i : Fin n)
    (he : ∀ p, Adaptive.debit ok z b d p u i ↔ Adaptive.debit ok z b d p v i) :
    Adaptive.price ok z b d u i = Adaptive.price ok z b d v i := by
  unfold Adaptive.price
  exact choose_eq _ _ (exists_congr he)
include hr
theorem loss_eq : loss c ss d b (readAll r) = Adaptive.loss (bits c ss) (family c ss d) b d r := by
  refine loss_congr d b (bits c ss) (family c ss d) (fun _ => readAll r) r ?_
  intro p
  exact transport R c ss d b r hr (fun z T => 1 ≤ z.guesses d T)
      (fun z _ _ eq ext same => active_eq d z eq ext same) p
theorem price_eq (i : Fin n) : price c ss d b (readAll r) i =
    Adaptive.price (bits c ss) (family c ss d) b d r i := by
  refine price_congr d b (bits c ss) (family c ss d) (fun _ => readAll r) r i ?_
  intro p
  exact transport R c ss d b r hr (fun z T => ∃ a, Adaptive.probe d z T i a)
      (fun z _ _ eq ext same => request_eq d z eq ext same i) p
omit hr in
theorem charge (k : Place → Prop) :
    let S := accepted R c ss k
    (∑ U ∈ S, loss c ss d b U) / S.card ≤ (∑ U ∈ S, ∑ i, price c ss d b U i) / S.card := by
  refine le_trans (physical R c ss k (loss c ss d b)).le ?_
  refine le_trans ?_ (physical R c ss k (fun U => ∑ i, price c ss d b U i)).ge
  refine le_trans ?_ (le_trans (loaded c ss d R b k) ?_)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro u hu
    simp only [rows,band,mem_filter,surroundings_mem] at hu
    exact (loss_eq R c ss d b u hu.2).le
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro u hu
  simp only [rows,band,mem_filter,surroundings_mem] at hu
  exact sum_le_sum (fun i _ => (price_eq R c ss d b u hu.2 i).ge)
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
