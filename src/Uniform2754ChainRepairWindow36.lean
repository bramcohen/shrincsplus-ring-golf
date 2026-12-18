import Uniform2754ChainRepairAlmost
import Uniform2754ChainRepairAnchorSite
import Uniform2754ChainRepairExposure
import Uniform2754ChainRepairFinish
import Uniform2754ChainRepairLanding
import Uniform2754ChainRepairOpen
import Uniform2754ChainRepairPopulation
import Uniform2754ChainRepairRefill
import Uniform2754ChainRepairReplay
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


namespace Coins

variable {v u : Role} {t : Tape}

theorem lastLit (b : 36≤B) (h : allowed B v) :
    lit (siteAt 0) B (simulated B t v) (B+v.lag) := by
  have x : (simulated B t v).site (B+v.lag)=siteAt v.offset := right _ _ _
  obtain ⟨l,_,e⟩ := h
  refine ⟨by omega,by omega,?_⟩
  rcases e with ⟨j,p⟩|⟨j,p⟩
  · rw [j,p,Nat.add_zero] at x
    exact Or.inl ⟨by omega,x⟩
  apply Or.inr
  rw [Nat.add_sub_cancel_left]
  refine ⟨v.offset-1024,by omega,by omega,?_⟩
  change (FrameOf.mk (siteAt 0) false).atSite v.lag
    ((simulated B t v).site (B+v.lag)) (1024+(v.offset-1024))
  rw [x,show 1024+(v.offset-1024)=v.offset by omega]
  simp [FrameOf.atSite,Geometry.same,Geometry.orient,siteAt]
  omega

theorem lastOffset (b : 36≤B) (h : allowed B v) : 0≤v.offset ∧ v.offset<2049 := by
  have a : size v.lag≤512 := (size_mono (show v.lag≤9 by have := h.1;omega)).trans (by decide)
  rcases h.2.2 with e|e <;> omega

theorem lastUnique (b : 36≤B) (h : allowed B v) (g : allowed B u)
    (x : start B t v=start B t u) (m : exposes v.bits t ≠0) (z : exposes u.bits t ≠0) :
    v=u := by
  have e := lastLit (t:=t) b h
  rw [simulated,x] at e
  have l : v.lag=u.lag := Nat.add_left_cancel (lit.unique e (lastLit (t:=t) b g))
  have a : (through t (start B t v)).site (B+v.lag)=siteAt v.offset := right _ _ _
  have c : (through t (start B t u)).site (B+u.lag)=siteAt u.offset := right _ _ _
  rw [l,x,c] at a
  have o : v.offset=u.offset := by
    have j := congrArg Fin.val a
    simp only [siteAt] at j
    have p := lastOffset b h
    have q := lastOffset b g
    omega
  have t1 := h.2.1
  have t2 := g.2.1
  have y := same m z (by omega) (by omega)
  cases v;cases u;congr
#print axioms lastUnique
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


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


namespace Coins

variable {T : Finset (Fin n)} {v : DrawRanks n} {o : Anchor n k B}

def place (B : ℕ) (T : Finset (Fin n)) (r : Fin n → Tape) (e : Shape n) (i : Fin n) : Seed :=
  (if i∈T then start B (r i) (e.2 i) else backward (r i) B (siteAt 0),r i)

theorem placeMem (r : Fin n → Tape) (e : Shape n) :
    place B T r e ∈ Fintype.piFinset (pool B T) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases h : i∈T <;> simp [pool,place,h]

theorem landLength {e : Shape n} (h : landing o T v e) :
    e.1.length=46-B ∧ ∀ i∈T,B+(e.2 i).lag+(e.2 i).bits.length=46 := by
  obtain ⟨_,_,_,_,u,t,_⟩ := h
  exact ⟨by rw [u];exact (readBitsOk _ _ _).1,fun i hi => (t i hi).2.1.1.2.1⟩

theorem placeUnique (b : 36≤B) {t : Tape} {r u : Fin n → Tape} {e f : Shape n}
    (h : landing o T v e) (g : landing o T v f)
    (x : score T e (t,r)≠0) (z : score T f (t,u)≠0)
    (q : place B T r e=place B T u f) : (r,e)=(u,f) := by
  have a : r=u := funext fun i => congrArg Prod.snd (congrFun q i)
  subst u
  refine congrArg (fun s : Shape n => (r,s)) ?_
  apply Prod.ext
  · exact same (seen x).1 (seen z).1 ((landLength h).1.trans (landLength g).1.symm)
      ((landLength h).1.le.trans (Nat.sub_le _ _))
  obtain ⟨_,_,_,_,_,m,p⟩ := h
  obtain ⟨_,_,_,_,_,l,j⟩ := g
  funext i
  by_cases w : i∈T
  · have eq := congrArg Prod.fst (congrFun q i)
    simp only [place,if_pos w] at eq
    exact lastUnique b (m i w).2.1.1 (l i w).2.1.1 eq ((seen x).2 i w) ((seen z).2 i w)
  exact (p i w).trans (j i w).symm

def decoded (o : Anchor n k B) (T : Finset (Fin n)) (v : DrawRanks n) (t : Tape)
    (a : Fin n → Seed) :=
  ∃ r e, landing o T v e ∧ score T e (t,r)≠0 ∧ a=place B T r e

theorem landCount (b : 36≤B) (t : Tape) (W : Finset (Shape n))
    (good : ∀ e∈W,landing o T v e) :
    (∑ r : Fin n → Tape,∑ e∈W,score T e (t,r)) ≤
      ∑ a∈Fintype.piFinset (pool B T),Masks.ind (decoded o T v t a) := by
  let R := (univ ×ˢ W).filter fun p => score T p.2 (t,p.1) ≠ 0
  let F := fun p : (Fin n → Tape) × Shape n => place B T p.1 p.2
  have eq : (∑ r : Fin n → Tape,∑ e∈W,score T e (t,r)) = (R.card:ℚ) := by
    refine Eq.trans (b:=∑ p∈univ ×ˢ W,score T p.2 (t,p.1)) (by rw [sum_product]) ?_
    rw [show (R.card:ℚ)=∑ _∈R,(1:ℚ) by simp]
    unfold R
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split
    · exact scored (by assumption)
    exact not_ne_iff.mp (by assumption)
  simp only [eq,Masks.ind,sum_boole]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn F ?_ ?_
  · intro a h
    obtain ⟨m,l⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨placeMem _ _,a.1,a.2,good _ (mem_product.mp m).2,l,rfl⟩
  rintro ⟨r,e⟩ h ⟨u,f⟩ j q
  obtain ⟨m,l⟩ := mem_filter.mp h
  obtain ⟨n,p⟩ := mem_filter.mp j
  exact placeUnique b (good _ (mem_product.mp m).2) (good _ (mem_product.mp n).2) l p q
#print axioms landCount
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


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


namespace Coins

variable {T : Finset (Fin n)} {v : DrawRanks n} {o : Anchor n k B}

theorem scaleDraw (F : Draw n → ℚ) :
    avg F * (2^46:ℚ)^n = avg (fun t => ∑ r,F (t,r)) := by
  have c : (Fintype.card (Fin n → Tape):ℚ)=(2^46:ℚ)^n := by
    simp only [Fintype.card_fun,Fintype.card_fin,Tape,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  unfold avg; dsimp only [Draw]
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,c,div_mul_eq_mul_div,
    mul_div_mul_right _ _ (by positivity)]

theorem landRate (b : 36≤B) (W : Finset (Shape n)) (good : ∀ e∈W,landing o T v e) :
    (∑ e∈W,Plan.cost T e)*(2^46:ℚ)^n ≤
      avg (fun t => ∑ a∈Fintype.piFinset (pool B T),Masks.ind (decoded o T v t a)) := by
  have eq : (∑ e∈W,Plan.cost T e)=avg (fun r => ∑ e∈W,score T e r) := by
    unfold avg
    rw [sum_comm (s:=univ),sum_div]
    refine sum_congr rfl fun e h => ?_
    obtain ⟨j,p⟩ := landLength (good e h)
    exact (exactCost T e (by omega) (fun i w => by have := p i w;omega)).symm
  rw [eq,scaleDraw]
  exact avgMono fun t => landCount b t W good

theorem landMean (b : 36≤B) {C : ℕ → ℚ} (P : Finset (Fin n) → Round n → Prop)
    (u : ∀ T v t a,decoded o T v t a → P T (v,t,a))
    (p : ∀ T, wholeMean (pool B T) (fun r => Masks.ind (P T r)) ≤
      C T.card * T.card.factorial * (2^46:ℚ)^n) : landingCeiling o C := by
  intro T W h
  apply (mul_le_mul_iff_left₀ (by positivity : 0<(2^46:ℚ)^n)).mp
  refine le_trans ?_ (p T)
  rw [avg,div_mul_eq_mul_div,sum_mul]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun v _ => (landRate b (W v) (h v)).trans ?_
  apply avgMono
  intro t
  refine sum_le_sum fun a _ => ?_
  simp only [Masks.ind]
  split
  · rename_i m
    rw [if_pos (u T v t a m)]
  split <;> norm_num
#print axioms landMean
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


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


namespace Coins

variable {v : Role} {t : Tape} {b : Bucket n} {i : Fin n} {r : Draw n}
theorem actualLit {a : Ticket} (b : 36≤B) (h : contact k B x a v) :
    lit ((Event.path k x).site B) B (Event.path k a) (B+v.lag) := by
  obtain ⟨⟨l,_,e⟩,p,_⟩ := h
  refine ⟨by omega,by omega,?_⟩
  rcases e with ⟨j,m⟩|⟨j,m⟩
  · apply Or.inl
    refine ⟨by omega,Fin.ext ?_⟩
    simp only [j,m,Nat.add_zero,FrameOf.atSite,Geometry.same,Geometry.orient,
      Bool.false_eq_true,if_false,show size 0=1 by decide,one_mul] at p
    omega
  apply Or.inr
  rw [Nat.add_sub_cancel_left]
  refine ⟨v.offset-1024,by omega,by omega,?_⟩
  change (FrameOf.mk _ false).atSite v.lag ((Event.path k a).site (B+v.lag)) _
  rw [show 1024+(v.offset-1024)=v.offset by omega]
  exact p

theorem pair36 (h : contact k 36 x (b i) v)
    (ca : exposes v.bits (r.2 i) ≠ 0) (ta : exposes (readBits x 36 (46-36)) r.1 ≠ 0) :
    Pairing 36 ((Event.path k x).site 36) (Event.path k (b i)) (Event.path k x)
      (simulated 36 (r.2 i) v) (target 36 r) (36+v.lag) := by
  have a : tracks k ((Event.path k x).site 36) 36 v (b i) := ⟨h.1.2.1,h.2⟩
  have eq : (target 36 r).site 36=siteAt 0 := right _ _ _
  refine ⟨h.1.1, Or.inr (Or.inl (actualLit le_rfl h)), Or.inr (Or.inl ?_),
    fun _ g m => followsRole a ca g m,fun _ g m => followsTarget (r:=r) k ta g m,le_rfl⟩
  rw [eq]
  exact lastLit le_rfl h.1
#print axioms pair36
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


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


namespace Coins

variable {E : ℕ → ℕ → ℚ}
def finalPass (T K : Finset (Fin n)) (z : Round n) :=
  ends (goal 36 z.2.1) z.1 T K z.2.2

def finalEvent (T : Finset (Fin n)) (z : Round n) :=
  ∃ l f,Finish (goal 36 z.2.1) (play ∘ z.2.2) z.1 T l f

theorem finalSplit (T : Finset (Fin n)) (z : Round n) :
    Masks.ind (finalEvent T z) = ∑ K∈T.powerset,Masks.ind (finalPass T K z) := by
  let S := central (play ∘ z.2.2) (goal 36 z.2.1) 36 T
  have m : S∈T.powerset := mem_powerset.mpr (filter_subset _ _)
  rw [sum_eq_single_of_mem S m]
  · simp [finalPass,ends,S,finalEvent]
  intro K _ e
  rw [Masks.ind,if_neg (fun h => e h.1)]

theorem finalAverage (T K : Finset (Fin n)) (m : K⊆T) (e : correct n E) :
    wholeMean (pool 36 T) (fun z => Masks.ind (finalPass T K z)) ≤
      (2^46:ℚ)^n * terminalFee T K E := by
  have eq : wholeMean (pool 36 T) (fun z => Masks.ind (finalPass T K z)) =
      avg (fun v => avg (fun t => renewCount 36 (pool 36 T) T K v t)) := by
    rw [renewed (fun i => poolStable T i (by decide))]
    unfold wholeMean
    rw [avgSwap]
    exact congrArg avg (funext fun _ => avgSwap _)
  rw [eq,avgSwap,terminalFee,if_pos m,←avgConst (A:=Tape) ((2^46:ℚ)^n * _)]
  apply avgMono
  intro t
  rw [averageEarlier T,←avgConst (A:=DrawRanks n) ((2^46:ℚ)^n * _)]
  exact avgMono fun _ => nearEnd m e

theorem finalBound (T : Finset (Fin n)) (e : correct n E) :
    wholeMean (pool 36 T) (fun z => Masks.ind (finalEvent T z)) ≤
      (2^46:ℚ)^n * allocate E T.card := by
  rw [←book T,mul_sum]
  refine le_trans ?_ (sum_le_sum fun K h => finalAverage T K (mem_powerset.mp h) e)
  let F := fun (K : Finset (Fin n)) v t => ∑ x∈Fintype.piFinset (pool 36 T),
      Masks.ind (finalPass T K (v,t,x))
  simp only [wholeMean,finalSplit]
  rw [←avgLinear T.powerset (fun K v => avg (F K v))]
  apply avgMono
  intro v
  rw [←avgLinear T.powerset (fun K => F K v)]
  apply avgMono
  intro t
  unfold F
  rw [sum_comm]
#print axioms finalBound
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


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


namespace Coins

theorem decoded36 (T : Finset (Fin n)) (v : DrawRanks n) (t : Tape) (a : Fin n → Seed)
    (h : decoded (on36 n k) T v t a) : finalEvent T (v,t,a) := by
  obtain ⟨r,e,⟨x,b,s,l,m,p,_⟩,u,rfl⟩ := h
  obtain ⟨L,f,g,z,w⟩ := s
  refine ⟨L,f,finishRows g z w le_rfl l ?_⟩
  intro i j
  have y := seen u
  have h : exposes (readBits x 36 (46-36)) t≠0 := by rw [←m];exact y.1
  refine ⟨(p i j).1,36+(e.2 i).lag,?_⟩
  change Pairing 36 _ _ _ (play (place 36 T r e i)) _ _
  simp only [place,if_pos j]
  exact pair36 (r:=(t,r)) (p i j).2.1 (y.2 i j) h

theorem at36 {E : ℕ → ℕ → ℚ} {C : ℕ → ℚ}
    (g : correct n E) (p : ∀ i≤n,allocate E i ≤ C i*i.factorial) :
    landingCeiling (on36 n k) C := by
  refine landMean le_rfl finalEvent decoded36 ?_
  intro T
  refine (finalBound T g).trans ?_
  rw [mul_comm ((2^46:ℚ)^n)]
  apply mul_le_mul_of_nonneg_right (p _ _) (by positivity)
  simpa using card_le_univ T
#print axioms at36
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

