import Uniform2754TransportBottomDriverOuterServiceFixed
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
namespace Services
variable {sz : Sizes} {D K A : Type} {n : ℕ}
variable {P B : Type} [DecidableEq B] [Fintype P] [DecidableEq P] [Fintype B] [Nonempty B]
    (S : Finset B) (ok : P → Finset B)
def withinS (f : (P → B) → ℚ) (r : P → B) :=
  if ∀ p, r p ∈ S then f r else 0
def band (k : P → Prop) := (fiber (vector ok) k).filter (fun r => ∀ p, r p ∈ S)
theorem within_update (p : P) (r : P → B) (f : (P → B) → ℚ) :
    (∑ t ∈ ok p, withinS S f (Function.update r p t)) =
      if ∀ q, q ≠ p → r q ∈ S then ∑ t ∈ (ok p).filter (· ∈ S), f (Function.update r p t) else 0 := by
  have equiv (t : B) : (∀ q, Function.update r p t q ∈ S) ↔
      (∀ q, q ≠ p → r q ∈ S) ∧ t ∈ S := by
    constructor
    · intro h
      exact ⟨fun q ne => by simpa only [Function.update_of_ne ne] using h q,
        by simpa only [Function.update_self] using h p⟩
    rintro ⟨h,a⟩ q
    by_cases e : q=p
    · subst q; simpa only [Function.update_self] using a
    simpa only [Function.update_of_ne e] using h q e
  rw [sum_filter]
  by_cases h : ∀ q, q ≠ p → r q ∈ S
  · have ht : (∀ q, q ≠ p → r q ∈ S) = True := propext (iff_of_true h trivial)
    simp only [withinS,equiv,ht,true_and,if_true]
  simp only [withinS,equiv,h,false_and,if_false,sum_const_zero]

theorem restricted (k : P → Prop) (cost bill : P → (P → B) → ℚ)
    (idle : ∀ p r, r p ∉ ok p → cost p r ≤ bill p r)
    (active : ∀ p r, (∑ t ∈ (ok p).filter (· ∈ S), cost p (Function.update r p t)) ≤
      ∑ t ∈ (ok p).filter (· ∈ S), bill p (Function.update r p t))
    (event total : (P → B) → ℚ)
    (cover : ∀ r, vector ok r = k → event r ≤ ∑ p, cost p r)
    (bound : ∀ r, vector ok r = k → (∑ p, bill p r) ≤ total r) :
    (∑ r ∈ band S ok k, event r) / (band S ok k).card ≤
      (∑ r ∈ band S ok k, total r) / (band S ok k).card := by
  have eq (f : (P → B) → ℚ) : (counting (P → B)).ev (only ok k (withinS S f)) =
      (∑ r ∈ band S ok k, f r) / Fintype.card (P → B) := by
    rw [counting_ev]
    simp only [band,fiber,sum_filter]
    congr 1
    apply sum_congr rfl
    intro r _
    by_cases h : vector ok r = k <;> simp [only,h,withinS]
  have h : (counting (P → B)).ev (only ok k (withinS S event)) ≤
      (counting (P → B)).ev (only ok k (withinS S total)) := by
    refine aggregate ok k (fun p => withinS S (cost p)) (fun p => withinS S (bill p)) ?_ ?_ _ _ ?_ ?_
    · intro p r j
      unfold withinS
      split; exact idle p r j; exact le_rfl
    · intro p r
      rw [within_update,within_update]
      split; exact active p r; exact le_rfl
    · intro r j
      by_cases a : ∀ p, r p ∈ S
      · simpa [withinS,a] using cover r j
      simp [withinS,a]
    · intro r j
      by_cases a : ∀ p, r p ∈ S
      · simpa [withinS,a] using bound r j
      simp [withinS,a]
  rw [eq,eq] at h
  exact div_le_div_of_nonneg_right
    ((div_le_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)).mp h) (Nat.cast_nonneg _)
end Services
namespace Adaptive
variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} (ok : P → Finset Table)
    (z : P → (P → Table) → Config) (blank : Table) (d : Tape n)

theorem exterior (R : Table) (k : P → Prop) (aligned : ∀ p r, (z p r).good = ok p)
    (agree : ∀ r, vector ok r = k → ∃ trace, SameTrace ok z blank d r trace)
    (distinct : ∀ r, Function.Injective fun p => (frozen z blank p r).pos) :
    let W := Services.band (surroundings R) ok k
    (∑ r ∈ W, loss ok z blank d r) / W.card ≤ (∑ r ∈ W, ∑ i, price ok z blank d r i) / W.card := by
  refine Services.restricted (surroundings R) ok k (amount ok z blank d) (rent ok z blank d) ?_ ?_ _ _ ?_ ?_
  · intro p r h
    simp only [amount,rent,if_neg h,le_refl]
  · intro p r
    have h := (frozen z blank p r).fixed_adapt d R
    have good : (frozen z blank p r).good = ok p := aligned p _
    have inter : (frozen z blank p r).fixedGood R = (ok p).filter (· ∈ surroundings R) := by
      rw [←good]
      ext T
      simp only [Config.fixedGood,Bottom.Active.positive,Config.good,successes,mem_filter,mem_univ,true_and,and_comm]
    rw [inter] at h
    refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
    · apply sum_congr rfl
      intro T ht
      simp only [mem_filter] at ht
      replace ht := ht.1
      simp only [amount,frozen,Function.update_self,Function.update_idem,if_pos ht]
    · apply sum_congr rfl
      intro T ht
      simp only [mem_filter] at ht
      replace ht := ht.1
      simp only [rent,frozen,Function.update_self,Function.update_idem,if_pos ht]
  · intro r _
    have nn (p : P) : 0 ≤ amount ok z blank d p r := by
      unfold amount
      split
      · rename_i hp
        have good : (frozen z blank p r).good = ok p := aligned p _
        rw [←good] at hp
        simp only [Config.good,successes,mem_filter,mem_univ,true_and] at hp
        obtain ⟨out,h⟩ := hp
        rw [Config.guess_eq _ _ _ out h]
        exact Action.positive _ _ _ _ _
      exact le_rfl
    unfold loss
    split
    · rename_i h
      obtain ⟨p,hp,fail⟩ := h
      refine le_trans ?_ (single_le_sum (f:=fun p => amount ok z blank d p r) (fun p _ => nn p) (mem_univ p))
      rw [amount,if_pos hp]
      exact fail
    exact sum_nonneg (fun p _ => nn p)
  
  intro r hk
  obtain ⟨trace,ht⟩ := agree r hk
  exact togetherAt ok z blank d r trace ht (distinct r)
end Adaptive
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
open Uniform2754.Calls
def positionOf (k : Cell) (p : Position) : Prop :=
  (∃ r : Wire.Ring, r.packet = k.val ∧ r.p = p) ∨
    (∃ r : Wire.Root, r.packet = k.val ∧ r.p = p)
theorem unique {k : Cell} {p q : Position} (u : positionOf k p) (v : positionOf k q) :
    p = q := by
  rcases u with ⟨r,hr,rfl⟩|⟨r,hr,rfl⟩ <;> rcases v with ⟨s,hs,rfl⟩|⟨s,hs,rfl⟩
  · exact congrArg Wire.Ring.p (Wire.Ring.unique (hr.trans hs.symm))
  · exact (Wire.separate r s (hr.trans hs.symm)).elim
  · exact (Wire.separate s r (hs.trans hr.symm)).elim
  exact congrArg Wire.Root.p (Wire.Root.unique (hr.trans hs.symm))
def owner (k : Cell) : Place :=
  if h : ∃ p, positionOf k (Wire.widen p) then h.choose else 0
theorem owner_eq {k : Cell} {p : Place} (u : positionOf k (Wire.widen p)) : owner k = p := by
  have h : ∃ p, positionOf k (Wire.widen p) := ⟨p,u⟩
  rw [owner,dif_pos h]
  have he := congrArg Fin.val (unique h.choose_spec u)
  exact Fin.ext he
def readAll (r : Place → Table) (k : Cell) := r (owner k) k
def agreesAt (p : Place) (U T : Table) :=
  ∀ k, positionOf k (Wire.widen p) → U k = T k
theorem read_local (r : Place → Table) (p : Place) :
    agreesAt p (readAll r) (r p) := by
  intro k h
  rw [readAll,owner_eq h]
theorem shared {R : Table} {r : Place → Table}
    (h : ∀ p, r p ∈ surroundings R) (p : Place) :
    ∀ k, ¬LocalKey k → readAll r k = r p k := by
  intro k hk
  simp only [surroundings_mem] at h
  exact (h (owner k) k hk).trans (h p k hk).symm
theorem loaded {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz)
    (d : Tape n) (R b : Table) (k : Place → Prop) :
    let g := family c ss d
    let ok := bits c ss
    let S := band (surroundings R) ok k
    (∑ r ∈ S, Adaptive.loss ok g b d r) / S.card ≤
      (∑ r ∈ S, ∑ i, Adaptive.price ok g b d r i) / S.card := by
  refine Adaptive.exterior (bits c ss) (family c ss d) b d R k (fitting c ss d) ?_ ?_
  · intro r _
    exact ⟨_,Adaptive.synchronized (bits c ss) (family c ss d) b d r (Run.history (commonRun c ss d r) n)
      (fun p _ y h => Run.same (supplied c ss d r b p y h))⟩
  intro r p q h
  exact h
end Services
namespace Services
open Uniform2754.Calls
variable {U T : Table} {p : Place} (loc : agreesAt p U T) (m : Width) (b : Base)
include loc
theorem raw_eq (r : Wire.Ring) (h : r.p = Wire.widen p) : raw U r = raw T r :=
  congrArg Menu.label (loc ⟨r.packet,r.bound⟩ (.inl ⟨r,rfl,h⟩))
theorem root_eq (r : Wire.Root) (h : r.p = Wire.widen p) :
    truncate (Menu.label (U ⟨r.packet,r.bound⟩)) = truncate (Menu.label (T ⟨r.packet,r.bound⟩)) :=
  congrArg (fun z => truncate (Menu.label z)) (loc ⟨r.packet,r.bound⟩ (.inr ⟨r,rfl,h⟩))
theorem steps_eq (j i) :
    steps U (Wire.widen p) j i = steps T (Wire.widen p) j i := by
  funext d v
  unfold steps
  split
  · exact raw_eq loc _ rfl
  rfl
theorem q_eq (k : Owner m) (r s : Bool) :
    (physicalLayout m p).qchain U b k r s = (physicalLayout m p).qchain T b k r s := by
  unfold qchain
  simp only [physicalLayout,steps_eq loc]
  apply congrArg (fun f => Chain.mk f _)
  funext i
  exact raw_eq loc _ rfl
theorem h_eq (k : Owner m) (r : Bool) :
    (physicalLayout m p).hchain U b k r = (physicalLayout m p).hchain T b k r := by
  unfold hchain
  simp only [q_eq loc]
  simp only [physicalLayout,steps_eq loc]
  apply congrArg (fun f => Chain.mk f _)
  funext i
  exact raw_eq loc _ rfl
theorem chain_eq (k : Owner m) :
    (physicalLayout m p).chains U b k = (physicalLayout m p).chains T b k := by
  unfold chains
  rw [show (physicalLayout m p).qchain U b k = (physicalLayout m p).qchain T b k from
      funext fun r => funext fun s => q_eq loc m b k r s,
      show (physicalLayout m p).hchain U b k = (physicalLayout m p).hchain T b k from funext fun r => h_eq loc m b k r]
theorem del_eq (k : Owner m) (v : Menu.Half × Menu.Half) :
    (physicalLayout m p).delivered b U k v = (physicalLayout m p).delivered b T k v := by
  unfold delivered
  simp only [h_eq loc]
  exact root_eq loc _ rfl
theorem ret_eq (k : Owner m) (e : Search.Event) :
    (physicalLayout m p).returned b U k e = (physicalLayout m p).returned b T k e := by
  cases e <;> simp only [returned,del_eq loc]
end Services
namespace Services
variable {P X V : Type} [DecidableEq P] (select : X → P)
def diagonal (r : P → X → V) (x : X) := r (select x) x
def transpose (z : (X → V) × (P → X → V)) : (X → V) × (P → X → V) :=
  (diagonal select z.2,fun p x => if select x = p then z.1 x else z.2 p x)
theorem inverse : Function.Involutive (transpose (V:=V) select) := by
  rintro ⟨T,r⟩
  apply Prod.ext
  · funext x; simp only [transpose,diagonal,if_true]
  funext p x
  by_cases e : select x = p <;> simp only [transpose,diagonal,e,if_true,if_false]
variable [DecidableEq X] [Fintype P] [Fintype X] [Fintype V]
def replicas (S : Finset (X → V)) : Finset (P → X → V) :=
  univ.filter fun r => ∀ p, r p ∈ S
def Stable (S : Finset (X → V)) : Prop :=
  ∀ T ∈ S, ∀ r ∈ replicas (P:=P) S,
    transpose select (T,r) ∈ S ×ˢ (replicas S)
theorem reassemble (S : Finset (X → V)) (stable : Stable select S)
    (f : (X → V) → ℚ) :
    ((replicas (P:=P) S).card:ℚ) * (∑ T ∈ S, f T) =
      (S.card:ℚ) * (∑ r ∈ replicas S, f (diagonal select r)) := by
  let B := S ×ˢ (replicas (P:=P) S)
  have mem (z) (hz : z ∈ B) : transpose select z ∈ B :=
    stable z.1 (mem_product.mp hz).1 z.2 (mem_product.mp hz).2
  have eq : (∑ z ∈ B, f z.1) = ∑ z ∈ B, f (diagonal select z.2) := by
    refine sum_bij (fun z _ => transpose select z) mem (fun _ _ _ _ h => (inverse select).injective h)
      (fun z h => ⟨_,mem z h,inverse select z⟩) ?_
    intro z _
    exact congrArg (fun v : (X → V) × (P → X → V) => f v.1) (inverse select z).symm
  unfold B at eq
  simpa only [sum_product,sum_const,nsmul_eq_mul,←mul_sum] using eq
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
variable (R : Table)
theorem stable : Stable owner (surroundings R) := by
  intro T hT r hr
  simp only [surroundings_mem] at hT
  simp only [replicas,mem_filter,mem_univ,true_and,surroundings_mem] at hr
  simp only [mem_product,replicas,mem_filter,mem_univ,true_and,surroundings_mem,transpose,diagonal]
  constructor
  · intro k hk
    exact hr (owner k) k hk
  intro p k hk
  split
  · exact hT k hk
  exact hr p k hk
variable (r : Place → Table) (h : ∀ p k, ¬LocalKey k → r p k = R k)
    (m : Width) (p : Place) (sk : Menu.Answer)
    (policy : Bottom.EnvironmentData → Calls.Request) (fuel : ℕ)
include h in
theorem actual_iff (y : Cursor (Owner m) (Book m)) :
    Success m p sk policy (readAll r) fuel y ↔ Success m p sk policy (r p) fuel y := by
  have ext (k) (hk : ¬LocalKey k) : readAll r k = r p k :=
    (h (owner k) k hk).trans (h p k hk).symm
  have pre := known_evidence policy (readAll r) (r p) ext
  have up := Bottom.known_upper (readAll r) (r p) ext
  have pol : policy (Bottom.preassigned (readAll r)) = policy (Bottom.preassigned (r p)) :=
    Bottom.known_use policy (readAll r) (r p) ext
  have base := Bottom.base_eq sk (readAll r) (r p) ext
  unfold Success
  rw [pre,up,pol,base]
  rw [(physicalLayout m p).drive_ext (Bottom.base sk (r p)) (Bottom.base sk (r p)) (r p)
    (control m p (evidence policy (r p))) (readAll r) (chain_eq (read_local r p) m _)
    (ret_eq (read_local r p) m _)]
variable {sz : Sizes} (c : Common sz) (ss : Place → Spec sz)
def actualMask (U : Table) (i : Place) : Prop := U ∈ bits c ss i
include h in
theorem mask_eq : actualMask c ss (readAll r) = vector (bits c ss) r := by
  funext i
  apply propext
  simp only [actualMask,vector,bits,Config.good,core,successes,mem_filter,mem_univ,true_and]
  exact exists_congr (fun y => actual_iff R r h _ i _ _ _ y)
end Services
namespace Services
variable {P X V : Type} [DecidableEq P] [DecidableEq X] [Fintype P] [Fintype X] [Fintype V]
    (sel : X → P) (S : Finset (X → V)) (hs : Stable sel S)
    (mask : (X → V) → P → Prop) (ok : P → Finset (X → V))
    (coupled : ∀ r : P → X → V, (∀ p, r p ∈ S) → mask (diagonal sel r) = vector ok r)
    (k : P → Prop)
def sliceOf := S.filter (fun U => mask U = k)
include hs coupled
theorem masked (f : (X → V) → ℚ) :
    ((replicas (P:=P) S).card:ℚ) * (∑ U ∈ sliceOf S mask k, f U) =
    (S.card:ℚ) * ∑ r ∈ band S ok k, f (diagonal sel r) := by
  rw [sliceOf,sum_filter,reassemble sel S hs (fun U => if mask U = k then f U else 0)]
  apply congrArg (fun x : ℚ => (S.card:ℚ) * x)
  rw [replicas,sum_filter,band,sum_filter,fiber,sum_filter]
  apply sum_congr rfl
  intro r _
  by_cases h : ∀ p, r p ∈ S
  · rw [if_pos h,coupled r h]
    by_cases hv : vector ok r = k <;> simp only [if_pos h,hv,if_true,if_false]
  simp only [if_neg h,ite_self]
theorem normalized (ne : S.Nonempty) (f : (X → V) → ℚ) :
    (∑ U ∈ sliceOf S mask k, f U) / (sliceOf S mask k).card =
      (∑ r ∈ band S ok k, f (diagonal sel r)) /
        (band S ok k).card := by
  have hp : (0:ℚ) < (replicas (P:=P) S).card := Nat.cast_pos.mpr (card_pos.mpr
    ⟨fun _ => ne.choose,mem_filter.mpr ⟨mem_univ _,fun _ => ne.choose_spec⟩⟩)
  have hu : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  have eq := masked sel S hs mask ok coupled k (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at eq
  rw [←mul_div_mul_left _ _ hp.ne',masked sel S hs mask ok coupled k,eq,mul_div_mul_left _ _ hu.ne']
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
