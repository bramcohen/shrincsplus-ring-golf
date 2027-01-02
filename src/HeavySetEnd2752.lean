import HeavyJoint2752
import Uniform2754LatePrefixTariff
import Uniform2754LatePrefixBound
import HeavyPhysicalJoint2752
import HeavyFinalProfiles2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

def centerOffer (k : Fin 3) (z : Key) (tr : Trace n j) : RouteQuote (Fin n) (Pat n) :=
  fun r u =>
    let q := offer k z.2 tr r u
    { q with fee := if q.label.C.card = z.1 then q.fee else 0 }

theorem center_nn (k : Fin 3) (z : Key) (tr : Trace n j) (r u) :
    0 ≤ (centerOffer k z tr r u).fee := by
  simp only [centerOffer]
  split
  · exact offer_nn k z.2 tr r u
  · exact le_rfl

theorem center_cover (k : Fin 3) (hn : 0 < n) (hj : j < 44) (z : Key) :
    mass k hn hj z ≤ traceTotal (univ : Finset (Trace n j)) (centerOffer k z) := by
  unfold mass part
  rw [← traceAverage]
  apply avgMono
  intro x
  rw [bucketSum]
  apply avgMono
  intro y
  apply traceBound _ univ (regionPat k hn hj x)
    (fun tr : Trace n j => (centerOffer k z tr x.1 (fun i => (y i).1)).label)
  · intro H m H' m' eq
    obtain ⟨m,hy⟩ := mem_filter.mp m
    obtain ⟨m',hy'⟩ := mem_filter.mp m'
    exact region_eq k hn hj x (mem_filter.mp m).1 (mem_filter.mp m').1 eq hy hy'
  · intro tr _
    apply mul_nonneg (center_nn k z tr _ _)
    unfold Masks.ind
    split <;> norm_num
  · intro H m
    obtain ⟨m,hy⟩ := mem_filter.mp m
    obtain ⟨mr,lab⟩ := mem_filter.mp m
    obtain ⟨b,_,gen⟩ := builtFrom k hn hj x mr
    have hp : regionLabel k hn hj x H = z.2 := congrArg Prod.snd lab
    rw [regionLabel_pat] at hp
    obtain ⟨tr,mem,eq,cost⟩ := offer_covers k n j z.2 x y b _ gen
      (by rw [(represents k hn hj x mr).1]; exact hy) hp
    refine ⟨tr,mem,eq,?_⟩
    have count : (offer k z.2 tr x.1 (fun i => (y i).1)).label.C.card = z.1 := by
      rw [eq,patOf_C_eq]
      exact congrArg Prod.fst lab
    simp only [TraceQuote.pay,centerOffer,if_pos count]
    exact cost

def centerTariff (k : Fin 3) (z : Key) : Tariff n j :=
  fun tr x y => (centerOffer k z tr x.1 (fun i => (y i).1)).price

theorem center_trace (k : Fin 3) (hn : 0 < n) (hj : j < 44) (z : Key) :
    mass k hn hj z ≤ avg (fun x => avg (fun y => ∑ tr : Trace n j, centerTariff k z tr x y)) := by
  refine (center_cover k hn hj z).trans_eq ?_
  exact trace_on_tickets _ _

theorem center_gate (k : Fin 3) (z : Key) (tr : Trace n j) (x : Ticket) (y : Bucket n) :
    centerTariff k z tr x y =
      if (decode k x y tr).C.card = z.1 then tariff k z.2 tr x y else 0 := by
  simp only [centerTariff,centerOffer,TraceQuote.price,tariff,ite_mul,zero_mul]
  <;> rfl

theorem center_nonneg (k : Fin 3) (z : Key) (tr : Trace n j) (x : Ticket) (y : Bucket n) :
    0 ≤ centerTariff k z tr x y := by
  rw [center_gate]
  split
  · exact tariff_nn _ _ _ _ _
  · exact le_rfl

theorem center_positive {z : Key} {tr : Trace n j} {y : Bucket n}
    (pos : 0 < centerTariff k z tr x y) :
    (decode k x y tr).C.card = z.1 ∧ centerTariff k z tr x y = tariff k z.2 tr x y ∧
      0 < tariff k z.2 tr x y := by
  rw [center_gate] at pos ⊢
  split at pos
  · next h => exact ⟨h,if_pos h,pos⟩
  · exact (lt_irrefl _ pos).elim

def centerEnd (r : Row) (z : Key) (s : State) :=
  if min r.lanes s.center = z.1 then terminal r z.2.recent z.2.high z.2.mid s else 0

theorem centerEnd_nn (r : Row) (z : Key) (s : State) : 0 ≤ centerEnd r z s := by
  unfold centerEnd terminal
  split_ifs <;> norm_num

theorem center_done (lo : 12 ≤ j) (z : Key) {u : Frame n j}
    (ok : validFrame k (centerTariff k z) (j+1) u) (a : Ticket) (b : Bucket n)
    (ha : u.P a) (hb : history u.H b) :
    centerTariff k z u.prefixTrace a b ≤ u.factor * centerEnd (rowFor k n j) z u.state := by
  by_cases pos : 0 < centerTariff k z u.prefixTrace a b
  · obtain ⟨_,μ,p,D,h⟩ := ok
    have facts := h.localFacts ⟨a,b,u.prefixTrace⟩ ⟨pos,ha,hb,fun _ _ => rfl⟩
    obtain ⟨c,eq,full⟩ := center_positive pos
    have sz : (decode k a b u.prefixTrace).C.card ≤ n := by
      simpa using card_le_univ (decode k a b u.prefixTrace).C
    have same : u.state.center = (decode k a b u.prefixTrace).C.card := by
      rw [decoded_C]
      exact facts.core.center
    have clip : min (rowFor k n j).lanes u.state.center = z.1 := by
      rw [same,min_eq_right sz,c]
    rw [eq,facts.paid,centerEnd,if_pos clip]
    exact terminal_price lo z.2 facts.core facts.flags facts.disc full
  · exact (le_of_not_gt pos).trans (mul_nonneg ok.1 (centerEnd_nn _ _ _))

def centerBack (r : Row) (z : Key) : ℕ → State → ℚ
  | 0 => centerEnd r z
  | u+1 => step rankPrice r (r.last-u) (centerBack r z u)

def centerFuture (r : Row) (z : Key) (t : ℕ) :=
  centerBack r z (r.last+1-t)

theorem centerBack_nn (r : Row) (z : Key) (u : ℕ) : ∀ s, 0 ≤ centerBack r z u s := by
  induction u with
  | zero => exact centerEnd_nn r z
  | succ u ih => exact step_nn _ _ _ _ ih

theorem centerFuture_step (r : Row) (z : Key) {t : ℕ} (le : t ≤ r.last) :
    centerFuture r z t = step rankPrice r t (centerFuture r z (t+1)) := by
  unfold centerFuture
  rw [show r.last+1-t = r.last-t+1 by omega,centerBack,
    show r.last-(r.last-t) = t by omega,Nat.add_sub_add_right]

def centerFull (r : Row) (z : Key) :=
  value (centerEnd r z) (layers rankPrice r (r.last+1))

theorem center_forward (r : Row) (z : Key) :
    value (centerFuture r z 0) (initial r) ≤ centerFull r z := by
  have go (t : ℕ) (le : t ≤ r.last+1) :
      value (centerFuture r z 0) (initial r) ≤ value (centerFuture r z t) (layers rankPrice r t) := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [layers,value_collect]
      refine (ih (by omega)).trans (value_edges _ ?_)
      intro v _
      rw [centerFuture_step r z (by omega : t ≤ r.last)]
      exact step_bound rankPrice r t v.1 v.2 _ (centerBack_nn _ _ _)
  have h := go (r.last+1) le_rfl
  rw [show centerFuture r z (r.last+1) = centerEnd r z by
    rw [centerFuture,Nat.sub_self,centerBack]] at h
  exact h

theorem center_root (r : Row) (z : Key) (pos : 0 < r.width) :
    root r (centerFuture r z 0) ≤ centerFull r z / 2^256 :=
  (root_bound r pos _ (centerBack_nn _ _ _)).trans
    (div_le_div_of_nonneg_right (center_forward r z) (by positivity))

theorem center_frame (hj : j < 44) (lo : 12 ≤ j) (z : Key) {t : ℕ} (ht : t ≤ j+1)
    (u : Frame n j) (ok : Coherent k (centerTariff k z) t u) :
    (Frame.node (centerTariff k z) t u).charge ≤
      Frame.allowance u (centerFuture (rowFor k n j) z t) := by
  induction ht using Nat.decreasingInduction generalizing u with
  | self =>
    rw [show centerFuture (rowFor k n j) z (j+1) = centerEnd (rowFor k n j) z by
      unfold centerFuture rowFor
      dsimp only
      rw [Nat.sub_self,centerBack]]
    exact Frame.finish _ u _ (center_done lo z ok.1)
  | of_succ t le ih =>
    have ht : t ≤ j := by omega
    have sound : SoundTrace k (centerTariff (n:=n) (j:=j) k z) :=
      fun _ pos => (tariff_pos (center_positive pos).2.2).1
    obtain ⟨l,good,hit,cost⟩ := frame_step sound hj ht ok
    have covered := Frame.cover _ t u l (center_nonneg k z) hit
    rw [List.map_map] at covered
    rw [centerFuture_step (rowFor k n j) z ht]
    refine covered.trans (le_trans ?_ (cost _ (centerBack_nn _ _ _)))
    apply List.sum_le_sum
    intro v hv
    exact ih v (good v hv)

theorem center_full (k : Fin 3) (hn : 0 < n) (hj : j < 44) (lo : 12 ≤ j) (z : Key) :
    2^256 * mass k hn hj z ≤ centerFull (rowFor k n j) z := by
  rw [mul_comm,← le_div_iff₀ (by positivity : (0:ℚ) < 2^256)]
  refine (center_trace k hn hj z).trans ?_
  refine le_trans (box_root k (fun x y => ∑ tr : Trace n j, centerTariff k z tr x y)
    j (centerFuture (rowFor k n j) z 0) ?_) (center_root _ _ (Event.limits k).1)
  intro o S
  have bound := center_frame hj lo z (Nat.zero_le _) (Frame.first k o S)
    (initial_coherent k (centerTariff k z) o S)
  rw [Frame.first_node] at bound
  simpa only [Node.charge,rootNode,Frame.allowance,Frame.first,one_mul] using bound

theorem center_initial (k : Fin 3) (hn : 0 < n) (hj : j < 44) (lo : 12 ≤ j) (z : Key) :
    2^256 * mass k hn hj z ≤
      value (centerFuture (rowFor k n j) z 0) (initial (rowFor k n j)) := by
  rw [mul_comm,← le_div_iff₀ (by positivity : (0:ℚ) < 2^256)]
  refine (center_trace k hn hj z).trans ?_
  refine le_trans (box_root k (fun x y => ∑ tr : Trace n j, centerTariff k z tr x y)
    j (centerFuture (rowFor k n j) z 0) ?_)
    (root_bound _ (Event.limits k).1 _ (centerBack_nn _ _ _))
  intro o S
  have bound := center_frame hj lo z (Nat.zero_le _) (Frame.first k o S)
    (initial_coherent k (centerTariff k z) o S)
  rw [Frame.first_node] at bound
  simpa only [Node.charge,rootNode,Frame.allowance,Frame.first,one_mul] using bound

theorem value_sum {I : Type} (A : Finset I) (f : I → State → ℚ) (l : Layer) :
    value (fun s => ∑ i ∈ A, f i s) l = ∑ i ∈ A, value (f i) l := by
  induction l with
  | nil => simp [value]
  | cons v l ih => simp only [value_cons,ih,mul_sum,sum_add_distrib]

theorem step_sum {I : Type} (A : Finset I) (f : I → State → ℚ) (r : Row) (t : ℕ) (s : State) :
    step rankPrice r t (fun u => ∑ i ∈ A, f i u) s =
      ∑ i ∈ A, step rankPrice r t (f i) s := by
  unfold step
  induction expand r t s with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]
    simp only [stepValue,mul_sum]

def onSet (r : Row) (A : Finset (Cell n)) (t : ℕ) (s : State) :=
  ∑ z ∈ A, centerFuture r z.val t s

theorem set_initial (k : Fin 3) (hn : 0 < n) (hj : j < 44) (lo : 12 ≤ j) (A : Finset (Cell n)) :
    (∑ z ∈ A, 2^256 * mass k hn hj z.val) ≤
      value (onSet (rowFor k n j) A 0) (initial (rowFor k n j)) := by
  unfold onSet
  rw [value_sum A (fun z => centerFuture (rowFor k n j) z.val 0)]
  exact sum_le_sum fun z _ => center_initial k hn hj lo z.val

theorem set_nn (r : Row) (A : Finset (Cell n)) (t : ℕ) (s : State) :
    0 ≤ onSet r A t s := sum_nonneg fun _ _ => centerBack_nn _ _ _ _

theorem set_step (r : Row) (A : Finset (Cell n)) {t : ℕ} (ht : t ≤ r.last) :
    onSet r A t = step rankPrice r t (onSet r A (t+1)) := by
  funext s
  unfold onSet
  rw [step_sum A (fun z => centerFuture r z.val (t+1))]
  exact sum_congr rfl fun z _ => congrFun (centerFuture_step r z.val ht) s

def jointKey (z : Cell n) : _root_.Uniform2752.Heavy.Final.Profile :=
  ⟨z.val.1,z.val.2.recent,z.val.2.high,z.val.2.mid⟩

theorem jointKey_inj : Function.Injective (jointKey (n:=n)) := by
  rintro ⟨⟨c,⟨a,h,m⟩⟩,hc⟩ ⟨⟨d,⟨b,l,r⟩⟩,hd⟩ eq
  simp only [jointKey,_root_.Uniform2752.Heavy.Final.Profile.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  rfl

theorem end_two (r : Row) (A : Finset (Cell n)) (s : State) :
    onSet r A (r.last+1) s ≤ 2 := by
  have h := _root_.Uniform2752.Heavy.Final.width r s (A.image jointKey)
  rw [sum_image jointKey_inj.injOn] at h
  unfold onSet
  refine le_trans (sum_le_sum fun z _ => ?_) h
  simp only [centerFuture,Nat.sub_self,centerBack,centerEnd,terminal,
    _root_.Uniform2752.Heavy.Final.fits,jointKey]
  split_ifs <;> norm_num <;> grind

def pendingWeight (s : State) : ℚ := if s.pending then 5 else 1

theorem weight_one (s : State) : 1 ≤ pendingWeight s := by
  unfold pendingWeight
  split <;> norm_num

def retainedCell (r : Row) (l : Layer) (z : Cell n) := value (centerEnd r z.val) l

theorem set_end (r : Row) (A : Finset (Cell n)) (l : Layer) :
    value (onSet r A (r.last+1)) l = ∑ z ∈ A, retainedCell r l z := by
  simp only [onSet,centerFuture,Nat.sub_self,centerBack,retainedCell]
  exact value_sum A (fun z => centerEnd r z.val) l

theorem envelope_loss {I : Type} [Fintype I] (M Y : I → ℚ) (E : ℚ)
    (budget : ∀ A : Finset I, (∑ z ∈ A, 2^256 * M z) ≤ (∑ z ∈ A, Y z) + 2*E) :
    (∑ z, (max (Y z) (2^256 * M z) - Y z)) ≤ 2*E := by
  let A := univ.filter (fun z => Y z < 2^256 * M z)
  refine le_trans ?_ (sub_le_iff_le_add'.mpr (budget A))
  rw [← sum_sub_distrib]
  unfold A
  rw [sum_filter]
  refine sum_le_sum fun z _ => ?_
  split
  · next h => rw [max_eq_right h.le]
  · next h => rw [max_eq_left (le_of_not_gt h),sub_self]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
