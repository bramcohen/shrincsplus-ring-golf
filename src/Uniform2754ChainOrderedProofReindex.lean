import Uniform2754ChainOrderedProofSchedule
import Uniform2754ChainOrderedProofExpansion
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)


def premium (d : ℤ) : ℕ := min 2 (d.natAbs-1)

def cutoff (s lag r : ℕ) (d : ℤ) : ℕ :=
  if s-4 < r then (if lag=0 then 9-premium d else 7+lag)
  else if s-8 < r then 5+lag-premium d else 0

def active (s m : ℕ) :=
  univ.filter fun a : Fin n => a ∉ v.C ∧
    (a ∈ v.R → cutoff s (s-(j+1)) (v.r a) (v.d a) ≤ m)

theorem cutoffAge (s r l m : ℕ) (d : ℤ) (lo : -4 ≤ d) (hi : d ≤ 4)
    (dt : j+1 ≤ s) (time : r ≤ j+1) (fit : l+2 ≤ m) (short : m ≤ 10)
    (z : ℕ) (zh : z < 2^(j+1-r)) (endp : 0 < j+1-r → 0 < z)
    (touch : Reentry.Uniform2754.HighSource.release (j+1-r) l z d) :
    cutoff s (s-(j+1)) r d ≤ m := by
  have b : 10 ≤ j+1-r+l+premium d := by
    by_cases e : j+1-r+l ≤ 9
    · obtain ⟨p,q,w⟩ := releaseAge lo hi e zh endp touch
      unfold premium
      by_cases h : d.natAbs ≤ 1
      · have := w h;omega
      by_cases b : d.natAbs ≤ 2
      · have := q b;omega
      omega
    omega
  have c : premium d ≤ 2 := min_le_left ..
  unfold cutoff
  split_ifs <;> omega

theorem eligible (s : ℕ) (dt : j+1 ≤ s) (hh : h ≤ 11) (short : xs.length ≤ 10)
    (hb : Reentry.Uniform2754.HighSource.history v.H b) (e : realization k x j h b xs) :
    owners xs ⊆ active v s xs.length := by
  intro a ha
  obtain ⟨m,q,_⟩ := headSpec a ha
  have mark := (Cover.Band.Trail.after _ e _ m).1.2
  have fit := Cover.levels e hh _ m
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro c
    have ce : (Event.tapes k b).pos (heads xs a).key (j+1)=(Event.path k x).site (j+1) := by
      rw [q]
      exact v.center a c _ (hb a)
    have g := centerTooLate ce mark
    omega
  intro r
  obtain ⟨_,time,lo,hi⟩ := v.valid a r
  have site := v.site a r _ (hb a)
  rw [q] at mark
  obtain ⟨z,u,t,g⟩ := physicalRelease time site mark
  exact cutoffAge s _ _ _ _ lo hi dt time fit short z u t g
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {m : Fin 9} {g : List Tile}

theorem overcount {α β : Type} [DecidableEq β] (A : Finset α) (B : Finset β)
    (f : α → ℚ) (F : β → ℚ) (pos : ∀ y ∈ B,0 ≤ F y) (rel : α → β → Prop)
    (find : ∀ a ∈ A,∃ y ∈ B,rel a y ∧ f a ≤ F y)
    (unique : ∀ a c y,rel a y → rel c y → a=c) :
    (∑ a ∈ A,f a) ≤ ∑ y ∈ B,F y := by
  choose g hg hr hf using fun a : ↥A => find a.val a.property
  rw [←sum_attach]
  refine le_trans (sum_le_sum fun a _ => hf a) ?_
  have inj : Function.Injective g := by
    intro a b eq
    exact Subtype.ext (unique _ _ _ (hr a) (eq.symm ▸ hr b))
  rw [←sum_image inj.injOn]
  apply sum_le_sum_of_subset_of_nonneg
  · intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact hg a
  exact fun y h _ => pos y h

def templateSum (p : Fin 44) (m : Fin 9) (A : Finset (Fin n)) (W : Fin n → Rates) :=
  let d := m.val+3
  ∑ g ∈ templates (span p.val) d,
    ∑ S ∈ A.powersetCard d,(d.factorial:ℚ) * panelPrice p g W S

theorem sumRoute (v : Population k n p.val x) (ord : ordered p m) (hi : p.val <36)
    (pos : ∀ g S,0 ≤ panelPrice p g (rates v) S) :
    (∑ xs ∈ batches (p:=p) v m, netMass (p:=p) v xs) ≤ templateSum p m (active v 36 (m.val+3)) (rates v) := by
  let d := m.val+3
  let A := active v 36 d
  let P := Equiv.Perm (Fin d)
  let B := templates (span p.val) d ×ˢ (A.powersetCard d ×ˢ (univ : Finset P))
  let F := fun y : List Tile × Finset (Fin n) × P => panelPrice p y.1 (rates v) y.2.1
  have result : (∑ y ∈ B,F y)=templateSum p m (active v 36 (m.val+3)) (rates v) := by
    simp only [B,F,A,templateSum,sum_product,sum_const,card_univ,P,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,d]
  rw [←result]
  refine overcount _ B _ F (fun y _ => pos _ _) (fun L y =>
    L.map Cover.forget=y.1 ∧ owners L=y.2.1 ∧ Reentry.Uniform2754.HighSource.keys y.2.1 y.2.2=L.map Cover.Mark.key) ?_ ?_
  · intro L hL
    obtain ⟨len,b,hb,act⟩ := batchSpec (p:=p) v hL
    have short : L.length ≤ 10 := by
      unfold ordered at ord
      rw [if_pos (show p.val ≤35 by omega)] at ord
      omega
    have z := menuCode act (span_le _) (Or.inr (by omega))
    change L.length=d at len
    have allow := eligible v 36 hi (span_le _) short hb act
    rw [len] at z allow
    obtain ⟨route,set,σ,code⟩ := z
    refine ⟨(L.map Cover.forget,owners L,σ),mem_product.mpr ⟨List.mem_toFinset.mpr route,
      mem_product.mpr ⟨mem_powersetCard.mpr ⟨allow,(mem_powersetCard.mp set).2⟩,mem_univ _⟩⟩,⟨rfl,rfl,code⟩,?_⟩
    exact (massPanel v hL ord hi).le
  rintro a c y ⟨u,_,z⟩ ⟨w,_,q⟩
  exact uniqueMarks (u.trans w.symm) (z.symm.trans q)

theorem spareNN (a : Option (Fin n)) : 0 ≤ renewal (rates v) a := by
  cases a with
  | none => norm_num [renewal]
  | some i =>
    change 0 ≤ spareRate v (some i)
    simp only [spareRate,Option.elim]
    split
    · positivity
    exact rateNN v i

theorem panelNN (p : Fin 44) (g : List Tile) (S live : Finset (Fin n)) (s : Status) :
    0 ≤ panel p g S live s (rates v) := by
  unfold panel
  dsimp only
  apply sum_nonneg
  intro B _
  refine mul_nonneg (prod_nonneg fun i _ => by unfold fee;positivity) ?_
  apply sum_nonneg
  intro u _
  refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (div_nonneg
    (_root_.Uniform2754.ChainScalarProof.table8_nonnegative _ _) (Nat.cast_nonneg _))
  unfold orderedCost subsetCost
  exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => prod_nonneg fun i _ => spareNN v i)

theorem channelNN (S live : Finset (Fin n)) (i : Fin n) : 0 ≤ channel (rates v) S live i := by
  simp only [channel,rates]
  split_ifs <;> first | positivity | exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1)
    (one_le_pow₀ (by norm_num : (1:ℚ)≤2)) |>.trans (by norm_num))

theorem panelPriceNN (p : Fin 44) (g : List Tile) (S : Finset (Fin n)) :
    0 ≤ panelPrice p g (rates v) S := by
  have h (l : Finset (Fin n)) : 0 ≤ localPanel p g (rates v) S l := by
    have a := panelNN v p g S l .centered
    have b := panelNN v p g S l .pending
    have c := prod_nonneg (s:=univ) (fun i _ => channelNN v S l i)
    have d : 0 ≤ (2:ℚ)^(36-(p.val+1))-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    unfold localPanel
    positivity
  have z := mul_nonneg (prod_nonneg (s:=S) (fun i _ => (show 0 ≤ (rates v i).selected from v.rateNN i)))
    (sum_nonneg (s:=Sᶜ.powerset) fun i _ => h i)
  unfold panelPrice
  dsimp only
  split
  · exact div_nonneg z (by norm_num)
  exact z

def aggregate (p : Fin 44) (m : Fin 9) (k : Fin 3) (hn : 0<n) (x : Ticket) :=
  ∑ H ∈ regions k hn p.isLt x, let v := representative k hn p.isLt x H; probability (Reentry.Uniform2754.HighSource.history v.H) * templateSum p m (active v 36 (m.val+3)) (rates v)

def totalAggregate (p : Fin 44) (k : Fin 3) (i : Fin 28) :=
  ∑ m : Fin 9, if ordered p m then scale k i *
    (Load.unitCap k * avg (aggregate p m k (Nat.succ_pos i.val))) else 0

theorem invoiceEarly (k : Fin 3) (i : Fin 28) (lo : 32 ≤ p.val) (hi : p.val < 36) :
    direct p k i ≤ totalAggregate p k i := by
  refine (directEarlyP k i lo hi).trans ?_
  unfold scheduleBillP totalAggregate
  apply sum_le_sum
  intro m _
  split
  next ord =>
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Load.capPos k))
      (by unfold scale Load.commonPrice Load.common;positivity)
    refine avgMono fun y => le_trans (prices (Nat.succ_pos i.val)) ?_
    apply sum_le_sum
    intro H _
    exact mul_le_mul_of_nonneg_left (sumRoute _ ord hi (panelPriceNN _ p)) (probNN _)
  exact le_rfl
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
