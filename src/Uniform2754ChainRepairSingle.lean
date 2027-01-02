import Uniform2754ChainRepairReturn
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
noncomputable section
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable {X : Type} [DecidableEq X] {p : X → Path} {w : Path} {A V : Finset X}
    {i j n t : ℕ} {M : ℚ} {y : Site}

def tenthLag (i j n : ℕ) := min (if (0:ℤ) ∈ options 8 j n then 9 else 10) (44-(i+1))
def tenth (i j n : ℕ) := (2:ℚ)^j / 2^tenthLag i j n
structure Single (p : X → Path) (w : Path) (A : Finset X) (i j n : ℕ) (M : ℚ) : Prop where
  edge : Club p w A i j M
  kept : ∀ x ∈ A, inGroup (p x) w i 8 j n

namespace Single
variable (u : Single p w A i j n M)
include u
theorem costNN : 0 ≤ M * tenth i j n :=
  mul_nonneg u.edge.low (by unfold tenth;positivity)

theorem reuse (stop : t≤44) (av : V ⊆ A)
    (dest : ∀ a ∈ V,(p a).site t=y)
    (ret : ∀ a ∈ V,laterSite (p a) w i t ∨ t=44) :
    Sparse p blank V t (M*tenth i j n) := by
  rcases V.eq_empty_or_nonempty with z|⟨a,ha⟩
  · intro T st _
    have e : T=∅ := eq_empty_of_forall_notMem (fun x hx => by have := st hx;simp [z] at this)
    rw [e,card_empty,Nat.cast_zero,zero_mul]
    exact u.costNN
  have l := u.edge.first
  have h := u.edge.width
  have time : i+1+tenthLag i j n ≤ t := by
    rcases ret a ha with r|r
    · obtain ⟨x,m,e⟩ := u.kept a (av ha)
      obtain ⟨b,c⟩ := mem_Icc.mp (mem_filter.mp m).1
      have pos := size_pos j
      have hh : markAt (p a) w i j x := by
        refine ⟨b,by omega,?_⟩
        change (frame w i).atSite j ((p a).site (i+1+j)) (1024+x)
        rw [e];exact atTarget ..
      obtain ⟨a1,a2⟩ := delay hh (by omega) h r
      unfold tenthLag
      split
      · omega
      rename_i g
      by_contra! bad
      exact g (a2 (by omega) ▸ m)
    unfold tenthLag;omega
  have bound : 8 ≤ tenthLag i j n ∧ tenthLag i j n ≤ 10 := by
    unfold tenthLag;split <;> omega
  exact outerPrice (j:=j) (lag:=tenthLag i j n) (by omega) stop u.edge.hit u.edge.one av dest
    (by omega) (by omega)
end Single
end
noncomputable section
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable {X : Type} [DecidableEq X] {p : X → Path} {w : Path} {A V : Finset X}
    {i j n k r : ℕ} {M : ℚ}
namespace Single
variable (u : Single p w A i j n M)
include u
theorem run {r : Run} (v : r.valid8) (e : r.toll=1) :
    ((pool p w A r).card:ℚ) ≤ bits8 r * (M * tenth i j n) := by
  have d : r ≠ .dark := by rintro rfl; contradiction
  obtain ⟨_,l,k⟩ := Run.span8 v d
  have k1 := u.reuse (V:=pool p w A r) (t:=36+r.first8) (by omega)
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
    ((A.filter fun x => extendedSite (p x) c e.1=e.2).card:ℚ) ≤ M * tenth i j n := by
  let T := A.filter fun x => extendedSite (p x) c e.1=e.2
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
    Input p w A .pending (fun b => if b then M * tenth i j n else (options 8 j n).card*M) := by
  have a := u.edge.first
  refine ⟨Or.inl rfl,?_,?_,?_,?_,?_⟩
  · intro e;cases e
    · exact (Nat.cast_nonneg _).trans (u.edge.total (D:=options 8 j n) u.kept)
    exact u.costNN
  · intro v hv
    refine iff_of_false (fun he => ?_) (by decide)
    rw [show 36=i+1+(36-(i+1)) by omega] at he
    obtain ⟨_,m,sm⟩ := u.edge.mark hv
    exact sm.ne (returnCenter m (u.edge.width.trans (by decide)) (by omega) he).2
  · intro r v c
    by_cases e : r.toll=1
    · simpa only [e,decide_true,if_true] using u.run v e
    cases r with
    | dark =>
      have low : ((pool p w A .dark).card:ℚ) ≤ (options 8 j n).card*M :=
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (u.edge.total (D:=options 8 j n) u.kept)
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
theorem cross {q : ℕ}
    (order : i < k) (hi : k < 36) (small : r ≤ 8) (sub : V ⊆ A)
    (group : ∀ a ∈ V,inGroup (p a) w k 8 r q) :
    Club p w V k r (M * tenth i j n) := by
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

end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
