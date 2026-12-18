import Uniform2754ChainRepairInput
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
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

#print axioms Window.follow
#print axioms PairGroup.window
#print axioms zeroWindow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair

