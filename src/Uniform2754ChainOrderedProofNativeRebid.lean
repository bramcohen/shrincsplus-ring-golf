import Uniform2754ChainOrderedProofNative
import Uniform2754ChainLateProofPopulation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired
variable {j b c : ℕ} {A : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {g : Fin n → Status} {d : Fin n → ℤ} {z : Fin n}


def LivePacket.atPrefix (p : LivePacket k A w j M g d z) (hj : j<44)
    (pre : Paired.Forest.Prefix (j+1) w (Event.path k x)) :
    Incoming k n j x (onCore k ∘ A) := by
  refine ⟨free g,live g,fun a => atTime (j+1) (g a),d,z,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact disjoint_left.mpr fun _ h u => by
      have c := (mem_filter.mp h).2
      have q := (mem_filter.mp u).2
      simp_all
  · exact fun a => visibleCore (p.stage a).closed (p.stage a).ceiling hj
  · intro a h
    ext y
    rw [Function.comp_apply,onCore,(p.stage a).virgin (mem_filter.mp h).2,drawSite _ _ _ (by omega), pre.1 0 (by omega)]
    simp [←Fin.val_inj,Event.path]
  · intro a h y e
    rw [←drawSite _ _ _ hj, ←pre.1 _ le_rfl]
    exact (p.stage a).live (mem_filter.mp h).2 _ e
  · intro a h t l _
    have f := (p.stage a).closed
    rw [(mem_filter.mp h).2] at f
    exact stableCore f l
  · intro a h
    have o := outside a h
    cases e : g a with
    | released b i rad mark =>
      obtain ⟨_,q,r,_⟩ := (p.stage a).freed _ _ _ _ e
      obtain ⟨_,lo,hi,_⟩ := p.priced a _ _ _ _ e
      have := r.1
      simp only [atTime]
      omega
    | _ => simp [e] at o
  · intro a h y m
    have o := outside a h
    cases e : g a with
    | released b i rad mark =>
      have q := ((p.stage a).freed _ _ _ _ e).2.1
      simp only [atTime]
      rw [←drawSite k y _ (by omega),releaseFrame,←pre.1 _ (by omega),←pre.2 _ (by omega)]
      exact (p.priced a _ _ _ _ e).2.2.2 _ m
    | _ => simp [e] at o
  · exact fun a h => p.unique a (outside a h).1 (outside a h).2
  exact fun a _ _ l _ => stableCore (p.stage a).closed ((p.stage a).ceiling.trans l)

abbrev LivePopulation := Reentry.Uniform2754.HighSource.LateCount.Full.Population

def populationOf {H : Fin n → Ticket → Prop} (v : Incoming k n j x H)
    (paid : ∀ a, Exposed k (v.r a) (H a)) : LivePopulation k n j x := by
  let R := (v.U∪v.C)ᶜ
  have notin : ∀ a∈R,a∉v.U∪v.C := fun _ h => mem_compl.mp h
  exact {
    H:=H,R:=R,U:=v.U,C:=v.C,r:=v.r,d:=v.d,inner:=v.inner,
    all:=by intro a;unfold R;simp only [mem_union,mem_compl];tauto,
    disjoint:=disjoint_left.mpr fun a m t => notin a t (mem_union_left _ m),
    separate:=disjoint_left.mpr fun a m h => (mem_union.mp h).elim
      (fun t => notin a t (mem_union_right _ m)) (disjoint_left.mp v.separate m),
    valid:=fun a t => v.valid a (notin a t),
    site:=fun a t => v.site a (notin a t),
    unique:=fun a t => v.unique a (notin a t),
    stable:=fun a _ => paid a,
    untouched:=v.untouched,
    center:=v.center,
    stay:=fun a _ => v.exposed a}

def LivePacket.population (p : LivePacket k A w j M g d z) (hj : j<44)
    (pre : Paired.Forest.Prefix (j+1) w (Event.path k x)) :
    LivePopulation k n j x :=
    populationOf (p.atPrefix hj pre) (fun a => visibleCore (p.stage a).closed le_rfl ((p.stage a).ceiling.trans (Nat.succ_le_of_lt hj)))

#print axioms LivePacket.population
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Native
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 12000

open Cut Uniform2754.HighSource
open _root_.Alias29.Digest (Ticket)
variable {k : Fin 3} {n : ℕ}


def rebid (j b : ℕ) (z : Core k) (r : Ranks (Fin n)) (S : Fin n → Finset (Core k))
    (P : Occurrence) (x : Ticket) (h : Bucket n) :=
  let y := reorder k n (h,x)
  y.2.1 ∈ Fintype.piFinset S ∧ Cut.event k n P (patchCore (j+1) z y.1) y.2.1
    (clamp b r y.2.2.1) y.2.2.2

theorem rebidMean (j b : ℕ) (z : Core k) (r : Ranks (Fin n))
    (S : Fin n → Finset (Core k)) (P : Occurrence) :
    avg (fun x => probability (rebid j b z r S P x)) =
      avg (fun y => avg (fun a => avg (fun s =>
        Masks.ind (a ∈ Fintype.piFinset S)*observedAt k n P (patchCore (j+1) z y) a (clamp b r s)))) := by
  unfold probability
  rw [swapAvg,←avgProd (f:=fun y : Bucket n × Ticket =>
    Masks.ind (rebid j b z r S P y.2 y.1)),avgCongr (reorder k n),avgProd (A:=Core k)]
  simp only [avgProd (A:=Fin n → Core k),avgProd (A:=Ranks (Fin n)),
    rebid,Prod.mk.eta,Equiv.apply_symm_apply,indProd,avgTimes,observedAt]

theorem rebidPrice (j b : ℕ) (z : Core k) (r : Ranks (Fin n))
    (S : Fin n → Finset (Core k)) (P : Occurrence) :
    avg (fun x => probability (rebid j b z r S P x)) =
      (∑ a∈Fintype.piFinset S, fixedCell j b z r P a) /
        (Fintype.card (Fin n → Core k):ℚ) := by
  rw [rebidMean,swapAvg (A:=Core k) (B:=Fin n → Core k)]
  conv_lhs => rw [avg]
  refine congrArg (· / (Fintype.card (Fin n → Core k):ℚ)) ?_
  rw [←sum_subset (subset_univ (Fintype.piFinset S)) (by
    intro a _ h
    simp only [h,Masks.ind,if_false,zero_mul,avg,sum_const_zero,zero_div])]
  refine sum_congr rfl fun a h => ?_
  rw [fixedCell,enterEq,swapAvg (A:=Core k) (B:=Ranks (Fin n))]
  simp [h,priorDuty,Masks.ind]

#print axioms rebidPrice

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {b j : ℕ} {z : Core k} {A S : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {g : Fin n → Status} {d : Fin n → ℤ} {inner : Fin n}

def activeTicket (k : Fin 3) (y : Core k) (b : ℕ) (s : Vector11) (x : Ticket) :=
  (draw k).symm (y,fun i => if i.val<b then s i else (draw k x).2.1 i,(draw k x).2.2)

theorem activePrefix (j : ℕ) (hj : j<44) (y : Core k) (b : ℕ) (s : Vector11) (x : Ticket) :
    Paired.Forest.Prefix (j+1) (routeOf k z) (Event.path k
      (activeTicket k (patchCore (j+1) z y) b s x)) := by
  have m := patchPrefix (j+1) z y
  constructor
  · intro i hi
    rw [←drawSite k _ i (by omega),activeTicket,Equiv.apply_symm_apply]
    exact m.1 i hi
  intro i hi
  have e := sameDir k (activeTicket k (patchCore (j+1) z y) b s x) i (by omega)
  rw [activeTicket,Equiv.apply_symm_apply] at e
  exact (m.2 i hi).trans e

def activeBucket (k : Fin 3) (b : ℕ) (s : Ranks (Fin n)) (h : Bucket n) : Bucket n :=
  fun a => activeTicket k (draw k (h a)).1 b (fun i => s.1 i a) (h a)

theorem rebidApply (s : Ranks (Fin n)) (P : Occurrence) (x : Ticket) (h : Bucket n)
    (m : rebid j b z s A P x h) :
    history (onCore k ∘ A) h ∧ P k n (activeBucket k b s h)
      (activeTicket k (patchCore (j+1) z (draw k x).1) b s.2 x) := by
  refine ⟨Fintype.mem_piFinset.mp m.1,?_⟩
  have u : (fun a => (reorder k n).symm
    (patchCore (j+1) z (draw k x).1, (drawAll k (Fin n) h).1,
      clamp b s ((drawAll k (Fin n) h).2.1,(draw k x).2.1),
      (drawAll k (Fin n) h).2.2,(draw k x).2.2) |>.1 a) = activeBucket k b s h := by
    funext a
    simp only [reorder,Equiv.coe_fn_symm_mk,drawAll,Equiv.coe_fn_mk,activeBucket,activeTicket,clamp]
    congr 2
    refine Prod.ext ?_ rfl
    funext i
    by_cases e : i.val < b <;> simp [e]
  rw [←u]
  exact m.2

theorem coveredBill (packet : LivePacket k A (routeOf k z) j M g d inner)
    (s : Ranks (Fin n)) (P : Occurrence) (sub : ∀ a,S a⊆A a)
    (q : ℚ) (nn : 0≤q)
    (bound : avg (fun x => probability (rebid j b z s A P x)) ≤
      probability (history (onCore k ∘ A)) * (∏ a, (Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit (g a):ℚ)) * q) :
    ∑ a∈Fintype.piFinset S,fixedCell j b z s P a ≤ (∏ a,M a)*q := by
  let : Nonempty (Core k) := ⟨z⟩
  have h := (avgMono fun x => probMono (show ∀ y,rebid j b z s S P x y →
    rebid j b z s A P x y from fun y e =>
      ⟨Fintype.mem_piFinset.mpr fun a => sub a (Fintype.mem_piFinset.mp e.1 a),e.2⟩)).trans bound
  rw [rebidPrice,historyProb] at h
  simp only [Function.comp_apply,countCore,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    Fintype.card_fun,Nat.cast_pow,div_mul_eq_mul_div,←prod_mul_distrib] at h
  exact ((div_le_div_iff_of_pos_right (by positivity)).mp h).trans
    (mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => by positivity)
      (fun a _ => (packet.stage a).size)) nn)

#print axioms coveredBill

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Native
