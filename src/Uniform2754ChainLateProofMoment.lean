import Uniform2754HighSourceLast
import Uniform2754HighSourceExposure
import Uniform2754HighSourcePartition
import Uniform2754ChainLateProofDegree
import Uniform2754HighSourceOrbitClasses
import Uniform2752LateProfilesFastDP
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
noncomputable section
open Contacts Batch Finset Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {n r : ℕ} {k : Fin 3} {H G : Ticket → Prop}

def leafFactor (n r : ℕ) : ℚ := min 1 (2*n/2^(min 11 (46-r)))

theorem leaf (b : Bucket n) (h : Exposed k r H) (u : r≤46)
    (covers : ∀ x, G x → H x ∧ Guard (Event.terminal k ∘ b) (Event.terminal k x)) :
    probability G ≤ probability H * leafFactor n r := by
  have base := probNN H
  unfold leafFactor
  rw [mul_min_of_nonneg _ _ base,mul_one]
  refine le_min (probMono (fun x hx => (covers x hx).1)) ?_
  let dst (i : Fin n × Bool) := step ((Event.path k (b i.1)).site 45) i.2
  let C := probability H * (1 / 2^(min 11 (46-r)))
  have a : probability G ≤ ∑ _i : Fin n × Bool, C := by
    apply bucketUnion G univ (fun i x => H x ∧ (Event.path k x).site 46 = dst i)
    · intro x hx
      obtain ⟨h0,g⟩ := covers x hx
      obtain ⟨i,v⟩ := lastPairOfGuard k x b g (Event.terminal k x).v
      have e : (Event.path k x).site 46 = step (Event.terminal k x).mid (Event.terminal k x).v := by
        rw [(Event.path k x).follows 45,(Event.path k x).follows 44]
        rfl
      rcases v with v|v
      · exact ⟨(i,false),mem_univ _,h0,e.trans v⟩
      exact ⟨(i,true),mem_univ _,h0,e.trans v⟩
    exact fun i _ => pointAfter h u le_rfl (dst i)
  refine a.trans_eq ?_
  simp [C]
  ring
end
noncomputable section
open Cover Finset Contacts Batch Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 2400000

theorem capacity {n h t : ℕ} {xs : List (Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)}
    (e : Complete f p t h xs) (hh : h ≤ 11) : degree h xs.length ≤ n := by
  by_cases z : trim h xs.length
  · rw [degree,if_pos z]
    have u := atMostLoad e hh
    omega
  rw [degree,if_neg z]
  have u := (mem_powersetCard.mp (menuCode e hh (by unfold trim at z;omega)).2.1).2
  have a := card_le_univ (owners xs)
  rw [Fintype.card_fin,u] at a
  exact a

def sizes (n h : ℕ) (c : Fin 9) :=
  (Icc 3 (n+2)).filter (fun m => classOf m = c ∧ degree h m ≤ n)

theorem projectedClass (k : Fin 3) (n j h : ℕ) (hh : h ≤ 11) (c : Fin 9)
    (Q : Ticket → ℚ) (nonneg : ∀ x, 0≤Q x) (A : Ticket → Bucket n → Prop)
    (necessary : ∀ b x, completeClass j h hh c k n b x → A x b)
    (rate : Ticket → Fin n → ℚ)
    (each : ∀ x m, m ∈ sizes n h c → ∀ b xs, A x b → realization k x j h b xs → xs.length=m →
      probability (fun b => A x b ∧ shape k (Event.path k x) j (retain h m xs) b) ≤
        Q x * ∏ a ∈ owners (retain h m xs), rate x a)
    (pos : ∀ x a, 0≤rate x a) :
    occurrenceCost (completeClass j h hh c) k n ≤ Load.unitCap k *
      avg (fun x => ∑ m ∈ sizes n h c,
        (templates h m).card * (Q x * orderedCost univ (rate x) (degree h m))) := by
  apply casesCost k n _ (fun _ => sizes n h c) (fun x m => bySize k x j h m (A x))
  · intro x b e
    let xs := selected k n j h hh x b
    have a : realization k x j h b xs := by
      unfold xs selected
      rw [dif_pos e.1]
      exact (physicalShapes k n j h x b e.1 hh).choose_spec.1
    exact ⟨xs.length,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨(counted k n j h hh x b c e).1,atMostLoad a hh⟩,e.2,capacity a hh⟩,
      necessary b x e,xs,a,rfl⟩
  intro x m hm
  exact projection k x (Q x) (nonneg x) (A x) (rate x) hh (each x m hm) (pos x)
end
noncomputable section
open Cover Finset Contacts Batch Paired Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
variable {k : Fin 3} {n j h : ℕ} {A : Ticket → Bucket n → Prop}

theorem frame_eq (k : Fin 3) (hj : j < 46) {a : ℕ} (ha : j+1 ≤ a)
    (x : Ticket) (d : Bits n) : firstFrame k (Wide.replace x a d) j = firstFrame k x j := by
  have ht : (Event.path k (Wide.replace x a d)).dir j = (Event.path k x).dir j :=
    Wide.before x a d ha hj
  rw [firstFrame,firstFrame,Sibling,Sibling,ht,Wide.start k x a d (by omega : j ≤ a) (by omega)]

def eligible (k : Fin 3) (j h : ℕ) (s : Finset ℕ) (A : Ticket → Bucket n → Prop)
    (b : Bucket n) (x : Ticket) := ∃ m ∈ s, bySize k x j h m (A x) b

theorem eligibleExposed (hj : j < 46) (s : Finset ℕ) (b : Bucket n)
    (seen : Exposed k (j+1) (fun x => A x b)) :
    Exposed k (j+1) (eligible k j h s A b) := by
  rintro a ha z x d ⟨m,hm,u,xs,e,l⟩
  refine ⟨m,hm,seen a ha z x d u,xs,?_,l⟩
  rw [realization,frame_eq k hj ha]
  exact e

theorem afterLeaf (hj : j < 46) (hh : h ≤ 11) (c : Fin 9)
    (seen : ∀ b, Exposed k (j+1) (fun x => A x b))
    (needed : ∀ b x, completeClass j h hh c k n b x → A x b)
    (F : Ticket → ℕ → ℚ)
    (pay : ∀ x m, m ∈ sizes n h c → probability (bySize k x j h m (A x)) ≤ F x m) :
    occurrenceCost (completeClass j h hh c) k n ≤
      Load.unitCap k * (avg (fun x => ∑ m ∈ sizes n h c, F x m) * leafFactor n (j+1)) := by
  let s := sizes n h c
  let E := eligible k j h s A
  have cap (b : Bucket n) :
      probability (fun x => completeClass j h hh c k n b x) ≤ probability (E b) * leafFactor n (j+1) := by
    apply leaf b (eligibleExposed hj s b (seen b)) hj
    intro x e
    let xs := selected k n j h hh x b
    have a : realization k x j h b xs := by
      unfold xs selected
      rw [dif_pos e.1]
      exact (physicalShapes k n j h x b e.1 hh).choose_spec.1
    exact ⟨⟨xs.length,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨(counted k n j h hh x b c e).1,atMostLoad a hh⟩,e.2,capacity a hh⟩,
      needed b x e,xs,a,rfl⟩,e.1.1.1.2⟩
  rw [occurrenceCost,avgTimes]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  refine (avgMono cap).trans ?_
  simp_rw [mul_comm (probability _),avgTimes]
  rw [mul_comm (avg _)]
  apply mul_le_mul_of_nonneg_left _ (by unfold leafFactor; positivity)
  unfold probability
  rw [swapAvg (fun b x => Masks.ind (E b x))]
  apply avgMono
  intro x
  exact bucketUnion _ s (fun m => bySize k x j h m (A x)) (F x) (fun b e => e) (pay x)
end
noncomputable section
open Cover Finset Contacts Batch Paired Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

variable {k : Fin 3} {n j h : ℕ} {A : Ticket → Bucket n → Prop}

theorem meanSum {I : Type} (s : Finset I) (F : Ticket → I → ℚ) :
    avg (fun x => ∑ i ∈ s, F x i) = ∑ i ∈ s, avg (fun x => F x i) := by
  unfold avg
  rw [←sum_div,sum_comm]

def projectedBill (n j h : ℕ) (c : Fin 9) (M : ℕ → ℚ) :=
  (∑ m ∈ sizes n h c, (shapeCount h m:ℚ) * M (degree h m)) * leafFactor n (j+1)

theorem moment (hn : n ≤ 28) (hj : j < 46) (lo : 2 ≤ h) (hh : h ≤ 11) (c : Fin 9)
    (seen : ∀ b, Exposed k (j+1) (fun x => A x b))
    (needed : ∀ b x, completeClass j h hh c k n b x → A x b)
    (F : Ticket → ℕ → ℚ) (M : ℕ → ℚ)
    (pay : ∀ x m, m ∈ sizes n h c → probability (bySize k x j h m (A x)) ≤
      (templates h m).card * F x (degree h m))
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => F x d) ≤ M d)
    (nn : ∀ d ≤ n, 0 ≤ M d) :
    occurrenceCost (completeClass j h hh c) k n ≤ projectedBill n j h c M := by
  refine (afterLeaf hj hh c seen needed _ pay).trans ?_
  rw [projectedBill,←mul_assoc,meanSum,mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by unfold leafFactor; positivity)
  apply sum_le_sum
  intro m hm
  obtain ⟨u,_,v⟩ := mem_filter.mp hm
  have mh := (mem_Icc.mp u).2
  rw [avgTimes,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (upper _ v) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (shapeBound h m lo hh (by omega))) (nn _ v))

theorem mixture {I : Type} (s : Finset I) (x : Ticket) (m : ℕ) (hh : h ≤ 11)
    (Q : I → ℚ) (rate : I → Fin n → ℚ) (P : I → Bucket n → Prop)
    (nonneg : ∀ a ∈ s, 0 ≤ Q a) (pos : ∀ a ∈ s, ∀ u, 0 ≤ rate a u)
    (cover : ∀ b, A x b → ∃ a ∈ s, P a b)
    (each : ∀ a ∈ s, ∀ b xs, P a b → realization k x j h b xs → xs.length=m →
      probability (fun b => P a b ∧ shape k (Event.path k x) j (retain h m xs) b) ≤
        Q a * ∏ u ∈ owners (retain h m xs), rate a u) :
    probability (bySize k x j h m (A x)) ≤
      (templates h m).card * ∑ a ∈ s, Q a * orderedCost univ (rate a) (degree h m) := by
  rw [mul_sum]
  apply bucketUnion _ s (fun a => bySize k x j h m (P a))
  · rintro b ⟨hb,v⟩
    obtain ⟨a,ha,w⟩ := cover b hb
    exact ⟨a,ha,w,v⟩
  exact fun a ha => projection k x _ (nonneg a ha) _ _ hh (each a ha) (pos a ha)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
