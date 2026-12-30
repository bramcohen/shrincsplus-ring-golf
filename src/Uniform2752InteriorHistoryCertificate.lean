import Uniform2752InteriorHistoryBridge
import Uniform2752InteriorFoldSpill
import Uniform2752InteriorHistoryMatch

open scoped Classical
set_option autoImplicit false

/-! BandPort2752 §2 at the split-share handoff. The numerical
hypothesis concerns the sum over cases, before rounding. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
noncomputable section
set_option maxHeartbeats 800000

open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch

variable (F : ∀ k q, Family k q) {f : Kernel} {cs : Fin 3 → ℕ → ℕ}

def ScaledSound (f : Kernel) : Prop :=
  ∀ k q, 4 ≤ q → q ≤ 28 → ∀ c ∈ cases selected k q,
    avg (fun a => avg ((F k q).toPaths.sched selected c a)) ≤ handoff * kernelCost f k q c

def pairY (f : Kernel) (k : Fin 3) (q : ℕ) : ℕ :=
  ∑ c ∈ cases selected k q, f k q c (previous k q c)

def PairBound (f : Kernel) (cs : Fin 3 → ℕ → ℕ) : Prop :=
  ∀ k q, 4 ≤ q → q ≤ 28 →
    W k q * ((pairY f k q : ℚ) / ((16 * 2^k.val : ℚ)^q * 2^200)) ≤ cs k q

theorem pair_bound (pays : ∀ k q, (F k q).Pays)
    (event : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r → (F k (i.val+1)).E a r)
    (hf : ScaledSound F f) (wt : PairBound f cs)
    (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val + 1) :
    W k (i.val+1) * prob (i.val+1) (fun a r =>
      interiorD k (i.val+1) a r ∧ Helpers.A k (i.val+1) a r) ≤ handoff * cs k (i.val+1) := by
  let q := i.val+1
  have hi : q ≤ 28 := i.isLt
  let s := (F k q).toPaths.sched selected
  have h : prob q (fun a r => interiorD k q a r ∧ Helpers.A k q a r) ≤
      ∑ c ∈ cases selected k q, avg (fun a => avg (s c a)) := by
    unfold prob
    rw [← avg_fsum]
    refine avgMono fun a => ?_
    rw [← avg_fsum]
    refine avgMono fun r => ?_
    unfold Masks.ind
    split_ifs with hE
    · exact (F k q).toPaths.dom selected (Nat.succ_pos _) a r
        (covers F pays event k i lo a r hE.1 hE.2)
    · exact sum_nonneg fun c _ => (F k q).toPaths.nonneg selected c a r
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (wt k q lo hi)
    (show 0 ≤ handoff by norm_num [handoff]))
  rw [mul_left_comm handoff]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (W_nonneg k q)
  rw [pairY,Nat.cast_sum,Finset.sum_div,Finset.mul_sum]
  exact sum_le_sum (hf k q lo hi)

def tickSum (cs : Fin 3 → ℕ → ℕ) : ℕ :=
  ∑ k : Fin 3, ∑ i : Fin 28, if 4 ≤ i.val+1 then cs k (i.val+1) else 0

theorem tick_total (total : tickSum cs ≤ 2220768243) :
    (∑ k : Fin 3, ∑ i : Fin 28, if 4 ≤ i.val+1 then
      (spillTicks k (i.val+1) : ℚ) + handoff * cs k (i.val+1) else 0) ≤ 2233210306 := by
  have eq : (∑ k : Fin 3, ∑ i : Fin 28, if 4 ≤ i.val+1 then
      (spillTicks k (i.val+1) : ℚ) + handoff * cs k (i.val+1) else 0) =
      (tickSum spillTicks : ℚ) + handoff * tickSum cs := by
    simp only [tickSum,Nat.cast_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    split <;> simp
  have sp : tickSum spillTicks = 3752528 := spill_ceil_sum
  have cap : (tickSum cs : ℚ) ≤ 2220768243 := by exact_mod_cast total
  rw [eq,sp,handoff]
  linarith only [cap]

theorem joint_bound (pays : ∀ k q, (F k q).Pays)
    (event : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r → (F k (i.val+1)).E a r)
    (hf : ScaledSound F f) (wt : PairBound f cs) (total : tickSum cs ≤ 2220768243) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 := by
  have bound := joint_of_rows Helpers.A Helpers.B₁ Helpers.B₂ Helpers.B₃ Helpers.B₄
    Helpers.h₁ Helpers.h₂ Helpers.h₃ Helpers.h₄ Helpers.cover
    (fun k q => (spillTicks k q : ℚ)) (fun k q => handoff * cs k q)
    spill_ceil (pair_bound F pays event hf wt) (tick_total total)
  linarith only [bound]

#print axioms pair_bound
#print axioms tick_total
#print axioms joint_bound
end

/-! A slice fixes the external token data and sums over monomials
and labels together. Slices may use different layouts. The cover
is pointwise on original draws and may overlap after relaxation. -/
noncomputable section
open Finset Bands
set_option maxHeartbeats 800000

open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch RootElim
open _root_.Alias29.Digest (Ticket)

variable {k : Fin 3} {q : ℕ} {X : Type}

abbrev Draw (q : ℕ) := Bucket q → Ticket → ℚ

def normalized (k : Fin 3) (f : Draw q) : ℚ :=
  avg (fun a => avg (f a)) * ((16 * 2^k.val : ℚ)^q * 2^200)

theorem normalized_cover {S : Finset X} {f : Draw q} {g : X → Draw q} {cost : X → ℚ}
    (cover : ∀ a r, f a r ≤ ∑ x ∈ S, g x a r)
    (each : ∀ x ∈ S, normalized k (g x) ≤ cost x) :
    normalized k f ≤ ∑ x ∈ S, cost x := by
  have le : normalized k f ≤ normalized k (fun a r => ∑ x ∈ S, g x a r) :=
    mul_le_mul_of_nonneg_right (Law.avg_mono fun a => Law.avg_mono (cover a)) (by positivity)
  refine le.trans ?_
  unfold normalized
  simp_rw [avg_fsum]
  rw [sum_mul]
  exact sum_le_sum each

/-- A support injection is checked before erasing any negative tests.
Only the positive event needs an unconditional probability bound. -/
theorem inject_cover {J : Type} (S : Finset X) (T : Finset J)
    (mass : X → ℚ) (g : J → ℚ) (tag : X → J)
    (pos : ∀ j ∈ T, 0 ≤ g j)
    (into : ∀ x ∈ S, mass x ≠ 0 → tag x ∈ T)
    (inj : ∀ x ∈ S, mass x ≠ 0 → ∀ y ∈ S, mass y ≠ 0 → tag x = tag y → x = y)
    (cost : ∀ x ∈ S, mass x ≠ 0 → mass x ≤ g (tag x)) :
    ∑ x ∈ S, mass x ≤ ∑ j ∈ T, g j := by
  let U := S.filter fun x => mass x ≠ 0
  have eq : ∑ x ∈ U, mass x = ∑ x ∈ S, mass x := by
    refine sum_subset (filter_subset _ _) fun x hx out => ?_
    exact Classical.byContradiction fun ne => out (mem_filter.mpr ⟨hx,ne⟩)
  have sub : U.image tag ⊆ T := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact into x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have unique : Set.InjOn tag U := fun x hx y hy =>
    inj x (mem_filter.mp hx).1 (mem_filter.mp hx).2 y (mem_filter.mp hy).1 (mem_filter.mp hy).2
  rw [← eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => pos j hj))
  rw [sum_image unique]
  exact sum_le_sum fun x hx => cost x (mem_filter.mp hx).1 (mem_filter.mp hx).2

variable {ι ρ Ω Λ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
    {M : Model ι ρ} {I : Finset ρ}

theorem slice_bound (D : M.Histories I Ω Λ) (p : Ω → ι → ℚ)
    (g : Ω → Draw q) (f : Draw q) (common cap : ℚ) (nn : 0 ≤ common)
    (cover : ∀ a r, f a r ≤ ∑ x ∈ D.W, g x a r)
    (positive : ∀ x ∈ D.W, normalized k (g x) ≤ common *
      ((∏ t ∈ I, M.κ t ((D.plan x).terms t)) * ∏ y ∈ (D.plan x).present, p x y))
    (paid : D.mass p ≤ cap) : normalized k f ≤ common * cap := by
  have bound := mul_le_mul_of_nonneg_left paid nn
  unfold Model.Histories.mass at bound
  rw [mul_sum] at bound
  exact (normalized_cover cover positive).trans bound

#print axioms normalized_cover
#print axioms inject_cover
#print axioms slice_bound
end

/-! Interface between the pointwise slice cover and the full trace
bound. Each block tuple can have its own set of external slices. -/
noncomputable section
open Finset Bands
set_option maxHeartbeats 800000

open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)

variable {k : Fin 3} {q : ℕ} {F : Family k q} {c : Case}

structure Slices (F : Family k q) (c : Case) (g : Program State)
    (u : Program.Trace State 11) (B : Fin 11 → Type) [∀ i, Fintype (B i)] (X : Type) where
  code : Desc k q → Bucket q → Ticket → ∀ i, B i
  w : ∀ i, B i → ℚ
  pos : ∀ i t, 0 ≤ w i t
  localBound : ∀ i, ∑ t, w i t ≤ rowWeight u g i
  active : (∀ i, B i) → Finset X
  draw : (∀ i, B i) → X → Draw q
  cost : (∀ i, B i) → X → ℚ
  cover : ∀ z a r, parts F c u code z a r ≤ ∑ x ∈ active z, draw z x a r
  slices : ∀ z, ∀ x ∈ active z, normalized k (draw z x) ≤ cost z x
  external : ∀ z, ∑ x ∈ active z, cost z x ≤
    (g.init u.1 * g.guard (vert u.1 u.2 (Fin.last 11))) * ∏ i, w i (z i)

theorem full_of_slices {n : ℕ} {G : ℕ → ℕ → ℚ} {w : ℕ → State → State → ℚ}
    (pos : ∀ a b, 0 ≤ G a b)
    (data : ∀ u : Program.Trace State 11,
      ∃ (B : Fin 11 → Type) (_ : ∀ i, Fintype (B i)) (X : Type),
        Nonempty (Slices F c (program n q G w) u B X)) :
    FullPayment F c (program n q G w) := by
  intro u
  obtain ⟨B,fin,X,⟨s⟩⟩ := data u
  refine fiber_payment F c u _ s.code s.w s.pos s.localBound ?_ ?_
  · apply mul_nonneg
    · simp only [program,initial]
      split <;> positivity
    · simp only [program,terminal]
      split
      · exact mul_nonneg (pos _ _) (by positivity)
      · exact le_rfl
  · intro z
    exact (normalized_cover (k := k) (s.cover z) (s.slices z)).trans (s.external z)

#print axioms full_of_slices
end

/-! Conditional interface for the selected grid. Only traces with a
supported description require a physical history decomposition. -/
noncomputable section
open Finset Bands
set_option maxHeartbeats 800000


open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur Bands.Boundary
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets

variable {k : Fin 3} {q : ℕ} {F : Family k q} {c : Case} {f : Kernel}

def supported (F : Family k q) (c : Case) (u : Program.Trace State 11) : Prop :=
  ∃ x ∈ members F c u, ∃ a r, F.mass x a r ≠ 0

theorem inactive {u : Program.Trace State 11} (dead : ¬ supported F c u)
    (g : Program State) (nn : ∀ b s x, b < 11 → 0 ≤ g.w b s x) :
    Nonempty (Slices F c g u (fun _ => Unit) Empty) := by
  refine ⟨⟨fun _ _ _ _ => (),fun _ _ => 0,fun _ _ => le_rfl,?_,
    fun _ => ∅,fun _ _ _ _ => 0,fun _ _ => 0,?_,?_,?_⟩⟩
  · intro i
    rw [sum_const_zero]
    exact nn _ _ _ i.isLt
  · intro z a r
    rw [sum_empty]
    refine le_of_eq (sum_eq_zero fun x hx => ?_)
    exact Classical.byContradiction fun ne => dead ⟨x,(mem_filter.mp hx).1,a,r,ne⟩
  · intro z x
    exact Empty.elim x
  · intro z
    rw [sum_empty,prod_eq_zero (mem_univ (0 : Fin 11)) (by rfl),mul_zero]

structure Certificate (F : Family k q) (c : Case) (f : Kernel) where
  p : Inputs
  G : ℕ → ℕ → ℚ
  w : ℕ → State → State → ℚ
  phys : PhysicalRow
  H : ℕ → ℕ → ℕ → ℚ
  firstDate : Fin 11
  atDate : firstDate.val = c.2.2 / 4
  ends : Ends (16*2^k.val) q p G
  pos : ∀ a b, 0 ≤ G a b
  fit : EntryFit p.den p.blocks phys
  mix : MixFit p.front p.blocks H
  nn : ∀ b s x, b < 11 → 0 ≤ w b s x
  slices : ∀ u : Program.Trace State 11, supported F c u →
    ∃ (B : Fin 11 → Type) (_ : ∀ i, Fintype (B i)) (X : Type),
      Nonempty (Slices F c (program (16*2^k.val) q G w) u B X)
  first : ∀ s, PhysicalDate phys H p
    (scaled (program (16*2^k.val) q G w) firstDate handoff) addr firstDate.val s
  other : ∀ b, b < 11 → b ≠ firstDate.val → ∀ s,
    PhysicalDate phys H p (program (16*2^k.val) q G w) addr b s
  recur : RecurTarget p.den p.front p.T0 p.T4 p.blocks p.initial
  eval : p.roundedValue = some (f k q c (previous k q c))

theorem Certificate.bound (h : Certificate F c f) (hq : q ≤ 28) :
    avg (fun b => avg (F.toPaths.sched selected c b)) ≤ handoff * kernelCost f k q c := by
  refine schedule_bound h.firstDate _ h.ends hq h.pos h.fit h.mix h.nn
    (full_of_slices h.pos ?_) h.first h.other h.recur h.eval
  intro u
  by_cases live : supported F c u
  · exact h.slices u live
  · exact ⟨fun _ => Unit,inferInstance,Empty,inactive live _ h.nn⟩

theorem joint_of_certificates (families : ∀ k q, Family k q)
    (pays : ∀ k q, (families k q).Pays)
    (event : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r → (families k (i.val+1)).E a r)
    (cert : ∀ k q, 4 ≤ q → q ≤ 28 → ∀ c ∈ cases selected k q,
      Nonempty (Certificate (families k q) c f))
    {cs : Fin 3 → ℕ → ℕ} (wt : PairBound f cs) (total : tickSum cs ≤ 2220768243) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 := by
  refine joint_bound families pays event ?_ wt total
  intro k q lo hi c hc
  obtain ⟨h⟩ := cert k q lo hi c hc
  exact h.bound hi

#print axioms inactive
#print axioms Certificate.bound
#print axioms joint_of_certificates
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
