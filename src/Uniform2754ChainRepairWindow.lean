import Uniform2754ChainRepairReturn
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
noncomputable section
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable {X : Type} [DecidableEq X] {p : X → Path} {w : Path} {A B : Finset X}
    {i j : ℕ} {M : ℚ}
namespace PairGroup
variable (u : PairGroup p w A B i j M)
include u
theorem costNN : 0 ≤ M * returned i j :=
  mul_nonneg u.edge.low (by unfold returned;positivity)

theorem run {r : Run} (v : r.valid8) (e : r.toll=1) :
    ((pool p w (A ∪ B) r).card:ℚ) ≤ bits8 r * (M * returned i j) := by
  have d : r ≠ .dark := by rintro rfl; contradiction
  obtain ⟨_,l,k⟩ := Run.span8 v d
  have k1 := u.reuse (V:=pool p w (A ∪ B) r) (t:=36+r.first8) (by omega)
    (filter_subset _ _) (fun _ hx => prescribedSite8 (w:=w) (mem_filter.mp hx).2 e)
    (by
      intro x hx
      have a := Run.arriving8 v e
      have models := (mem_filter.mp hx).2
      rw [←models.2 _ (l.trans_le k)] at a
      have b := u.edge.first
      exact Or.inl (Or.inl ⟨by omega,usedAlias _ _ ((arrivalEq (p x) w (36+r.first8)).mp a)⟩))
  rw [bits8,mul_comm,←mul_div_assoc,mul_one]
  exact longPrice v d k1 (Subset.refl _) (w:=w) (fun _ hx => (mem_filter.mp hx).2)

theorem stamped {e : Pin} (hs : stamp w e) (c : Column) :
    (((A ∪ B).filter fun x => extendedSite (p x) c e.1=e.2).card:ℚ) ≤ M * returned i j := by
  let T := (A ∪ B).filter fun x => extendedSite (p x) c e.1=e.2
  rcases T.eq_empty_or_nonempty with empty|⟨v,hv⟩
  · change (T.card:ℚ) ≤ _
    rw [empty,card_empty,Nat.cast_zero]
    exact u.costNN
  obtain ⟨_,hit⟩ := mem_filter.mp hv
  apply sparseCount (d:=min e.1 44) (p:=p)
  refine u.reuse (y:=(p v).site (min e.1 44)) (min_le_right _ _) (filter_subset _ _) ?_ ?_
  · intro x hx
    have k := (mem_filter.mp hx).2.trans hit.symm
    by_cases q : e.1 ≤ 44
    · simpa only [extendedSite,if_pos q,min_eq_left q] using k
    rw [min_eq_right (by omega : 44 ≤ e.1)]
    simp only [extendedSite,if_neg q] at k
    exact singleStep k
  intro a ha
  by_cases q : 44 ≤ e.1
  · exact Or.inr (min_eq_right q)
  rw [min_eq_left (by omega : e.1 ≤ 44)]
  have hit' := (mem_filter.mp ha).2
  rw [extendedSite,if_pos (by omega : e.1≤44)] at hit'
  obtain ⟨d,r,br,x,lx,hx,rfl⟩ := hs
  have l := u.edge.first
  have pos := size_pos r
  refine Or.inl (Or.inr (Or.inl ⟨36+d.val,r,x,by omega,rfl,by omega,lx,by omega,?_⟩))
  change (p a).site (36+d.val+1+r) = target (frame w (36+d.val)) r x at hit'
  change (frame w (36+d.val)).atSite r ((p a).site (36+d.val+1+r)) (1024+x)
  rw [hit'];exact atTarget ..

theorem input (l : 26 ≤ i) :
    Input p w (A ∪ B) .pending (fun b => if b then M * returned i j else (1+2^j)*M) := by
  have a := u.edge.first
  refine ⟨Or.inl rfl,?_,?_,?_,?_,?_⟩
  · intro e;cases e
    · exact (Nat.cast_nonneg _).trans u.unused
    exact u.costNN
  · intro v hv
    refine iff_of_false (fun he => ?_) (by decide)
    rw [show 36=i+1+(36-(i+1)) by omega] at he
    rcases mem_union.mp hv with h|h
    · obtain ⟨_,m,sm⟩ := u.edge.mark h
      exact sm.ne (returnCenter m (u.edge.width.trans (by decide)) (by omega) he).2
    obtain ⟨_,m,sm⟩ := u.inner.mark h
    exact sm.ne (returnCenter m (u.inner.width.trans (by decide)) (by omega) he).2
  · intro r v c
    by_cases e : r.toll=1
    · simpa only [e,decide_true,if_true] using u.run v e
    cases r with
    | dark =>
      have low : ((pool p w (A ∪ B) .dark).card:ℚ) ≤ (1+2^j)*M :=
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans u.unused
      simpa [bits8,Run.finalBit8,Run.first8,Run.toll] using low
    | initial n => cases n <;> simp [Run.atSlot,Event.central,Status.live] at c
    | _ => exact (e rfl).elim
  · intro y _
    exact sparseCount (u.reuse (t:=44) (y:=y) le_rfl (filter_subset _ _)
      (fun _ hx => (mem_filter.mp hx).2) (fun _ _ => Or.inr rfl))
  intro e he
  rw [bandBox,←sum_boole,sum_product,sum_comm]
  simp only [sum_boole,if_true]
  refine (sum_le_sum (fun c _ => u.stamped he c)).trans ?_
  rw [sum_const,card_univ,cardColumn,nsmul_eq_mul,Nat.cast_ofNat,mul_comm]
end PairGroup
end
noncomputable section
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable {X : Type} [DecidableEq X] {p : X → Path} {w : Path} {A B V : Finset X}
    {i j k n r : ℕ} {M : ℚ}
theorem PairGroup.cross (u : PairGroup p w A B i j M)
    (order : i < k) (hi : k < 36) (small : r ≤ 8) (sub : V ⊆ A ∪ B)
    (group : ∀ a ∈ V,inGroup (p a) w k 8 r n) :
    Club p w V k r (M * returned i j) := by
  refine ⟨hi,small,u.costNN,fun a ha => (group a ha).hit,?_⟩
  intro T st eq
  rcases T.eq_empty_or_nonempty with z|⟨a,ha⟩
  · intro R sr _
    have e : R=∅ := eq_empty_of_forall_notMem (fun x hx => by have := sr hx; simp [z] at this)
    rw [e,card_empty,Nat.cast_zero,zero_mul];exact u.costNN
  refine u.reuse (t:=k+1+r) (y:=(p a).site (k+1+r)) (by omega) (st.trans sub)
    (fun x hx => eq x hx a ha) ?_
  intro b hb
  obtain ⟨x,l,t,e⟩ := (group b (st hb)).hit
  have pos := size_pos r
  exact Or.inl (Or.inr (Or.inl ⟨k,r,x,order,rfl,by omega,l,by omega,e⟩))

def tariff (i j : ℕ) (M : ℚ) : Bool → ℚ := fun reuse =>
  if j=0 then if reuse then reused i 0 M else M
  else if reuse then M * returned i j else (1+2^j)*M

structure Window (p : X → Path) (w : Path) (U : Finset X) (i j : ℕ) (M : ℚ) : Prop where
  idle : Input p w U .pending (tariff i j M)
  sleep : 28 ≤ i → i < 32 → ∀ a ∈ U,Models (p a) w 32 .dark
  carry : ∀ {k r n : ℕ} {V : Finset X}, i < k → k < 36 → r ≤ 8 → V ⊆ U →
    (∀ a ∈ V,inGroup (p a) w k 8 r n) → Club p w V k r (tariff i j M true)

theorem PairGroup.window (u : PairGroup p w A B i j M)
    (first : 26 ≤ i) : Window p w (A ∪ B) i j M := by
  refine ⟨?_,?_,?_⟩
  · rw [show tariff i j M = (fun b : Bool => if b then M * returned i j else (1+2^j)*M) from by
        funext b;rw [tariff,if_neg (Nat.ne_of_gt u.low)]]
    exact u.input first
  · intro lo hi a ha
    rcases mem_union.mp ha with b|b
    · exact u.edge.sleep lo hi (Subset.refl _) b
    exact u.inner.sleep lo hi (Subset.refl _) b
  intro k r n V o h s l m
  simpa only [tariff,if_neg (Nat.ne_of_gt u.low),if_true] using u.cross o h s l m

theorem zeroWindow (u : Club p w A i 0 M)
    (active : ∀ a ∈ A,inGroup (p a) w i 8 0 (width 0))
    (first : 26 ≤ i) : Window p w A i 0 M := by
  refine ⟨?_,?_,?_⟩
  · have c : (options 8 0 (width 0)).card=1 := by decide +kernel
    rw [show tariff i 0 M = (fun b : Bool => if b then reused i 0 M else M) from by funext b;rfl]
    simpa only [c,Nat.cast_one,one_mul] using
      u.ticket (D:=options 8 0 (width 0)) first active
  · exact fun lo hi _ b => u.sleep lo hi (Subset.refl _) b
  intro k r n V o h s l m
  simpa only [tariff,if_true] using u.cross o h s l m

theorem Window.follow {U : Finset X} (u : Window p w U i j M)
    (o : i < k) (lo : 26 ≤ k) (hi : k<36) (l : 1 ≤ r) (h : r≤7) (sub : A ∪ B ⊆ U)
    (e : ∀ a ∈ A,inGroup (p a) w k 8 r (width r))
    (m : ∀ a ∈ B,inGroup (p a) w k 8 (r+1) (width r)) :
    Window p w (A ∪ B) k r (tariff i j M true) :=
  PairGroup.window ⟨l,h,u.carry o hi (by omega) (subset_union_left.trans sub) e,
    u.carry o hi (by omega) (subset_union_right.trans sub) m,e,m⟩ lo
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
