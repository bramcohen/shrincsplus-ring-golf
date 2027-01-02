import Uniform2752InteriorParamMenu

/-! JointMenu2752. The event depends only on the base description. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Paths Batch Contacts.Sieve.Large Bands InteriorFoldRecur
open Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29.Digest (Ticket)
open Uniform2752InteriorBandSieveUpperRef (smallLoop small)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

def varyingSource (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (v : Bucket q → Ticket → ℕ) : Source k q where
  size := hi
  get a r := onTape k a r (placement k a r) (menuAt q (v a r))
  facts a r e _ := tapeFacts lo hi (completeAtLoad q) e
    (placement k a r) (menuAt q (v a r))

variable {k : Fin 3} {q : ℕ} (lo : 4 ≤ q) (hi : q ≤ 28)

theorem baseFixed (v : Bucket q → Ticket → ℕ) (a : Bucket q) (r : Ticket) :
    ((varyingSource k q lo hi v).family.data a r).base =
      ((varyingSource k q lo hi (fun _ _ => 0)).family.data a r).base := by
  rfl

def caseMass (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (c : Case) (a : Bucket q) (r : Ticket) : ℚ :=
  Masks.ind (interiorD k q a r ∧ Helpers.A k q a r ∧
    (descKey ((varyingSource k q lo hi (fun _ _ => 0)).family.data a r).base).Matches
      selected k q c)

theorem caseBound (v : Bucket q → Ticket → ℕ) (c : Case) (a : Bucket q) (r : Ticket) :
    caseMass k q lo hi c a r ≤
      (varyingSource k q lo hi v).family.toPaths.sched selected c a r := by
  let S := varyingSource k q lo hi v
  unfold caseMass Masks.ind
  split
  · rename_i e
    refine (S.covers e.1 e.2.1).trans ?_
    change (∑ x, S.family.mass x a r) ≤
      ∑ x, if (descKey x).Matches selected k q c then S.family.mass x a r else 0
    refine sum_le_sum fun x _ => ?_
    by_cases nz : S.family.mass x a r = 0
    · simp only [nz, ite_self, le_refl]
    · have ev : S.family.E a r := ⟨e.1,e.2.1⟩
      rw [Family.mass, if_pos ev] at nz
      have key := (S.family.data a r).key_of_mass nz
      have hit : (descKey x).Matches selected k q c := by
        rw [key]
        change (descKey ((varyingSource k q lo hi v).family.data a r).base).Matches selected k q c
        rw [baseFixed lo hi v a r]
        exact e.2.2
      rw [if_pos hit]
  · exact S.family.toPaths.nonneg selected c a r

theorem casePositive (c : Case) (a : Bucket q) (r : Ticket) :
    0 ≤ caseMass k q lo hi c a r := by
  unfold caseMass Masks.ind
  split <;> norm_num

theorem caseCover (a : Bucket q) (r : Ticket)
    (e : interiorD k q a r) (ok : Helpers.A k q a r) :
    1 ≤ ∑ c ∈ cases selected k q, caseMass k q lo hi c a r := by
  let S := varyingSource k q lo hi (fun _ _ => 0)
  obtain ⟨c,⟨hc,hit⟩,_⟩ := PathKey.unique (S.family.valid a r ⟨e,ok⟩) selected
    (by omega : 0 < q)
  refine le_trans ?_ (single_le_sum (f := fun c => caseMass k q lo hi c a r)
    (fun c _ => casePositive lo hi c a r) hc)
  unfold caseMass Masks.ind
  rw [if_pos ⟨e,ok,hit⟩]

theorem menuPair {f : Kernel}
    (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val + 1)
    (cert : ∀ c ∈ cases selected k (i.val+1), ∃ v : Bucket (i.val+1) → Ticket → ℕ,
      Nonempty (SourceCheck (varyingSource k (i.val+1) lo i.isLt v) c f)) :
    W k (i.val+1) * prob (i.val+1) (fun a r =>
      interiorD k (i.val+1) a r ∧ Helpers.A k (i.val+1) a r) ≤ handoff * exactPair f k (i.val+1) := by
  let q := i.val+1
  let s := caseMass k q lo i.isLt
  have h : prob q (fun a r => interiorD k q a r ∧ Helpers.A k q a r) ≤
      ∑ c ∈ cases selected k q, avg (fun a => avg (s c a)) := by
    unfold prob
    rw [← avg_fsum]
    refine avgMono fun a => ?_
    rw [← avg_fsum]
    refine avgMono fun r => ?_
    unfold Masks.ind
    split_ifs with hE
    · exact caseCover lo i.isLt a r hE.1 hE.2
    · exact sum_nonneg fun c _ => casePositive lo i.isLt c a r
  rw [exactPair,mul_left_comm handoff]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (W_nonneg k q)
  rw [pairY,Nat.cast_sum,Finset.sum_div,Finset.mul_sum]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨v,⟨d⟩⟩ := cert c hc
  refine le_trans ?_ d.bound
  exact avgMono fun a => avgMono fun r => caseBound lo i.isLt v c a r

theorem varyingJoint {f : Kernel}
    (checks : ∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28),
      ∀ c ∈ cases selected k q, ∃ v : Bucket q → Ticket → ℕ,
        Nonempty (SourceCheck (varyingSource k q lo hi v) c f))
    (price : 257 * exactSum f ≤ 572283269120) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843 := by
  have bound := joint_of_rows Helpers.A Helpers.B₁ Helpers.B₂ Helpers.B₃ Helpers.B₄
    Helpers.h₁ Helpers.h₂ Helpers.h₃ Helpers.h₄ Helpers.cover
    (fun k q => (spillTicks k q : ℚ)) (fun k q => handoff * exactPair f k q)
    spill_ceil (fun k i lo => by
      exact menuPair k i lo (checks k _ lo i.isLt)) (exactTotal price)
  linarith only [bound]


/-- A ticket pair contributing physical mass to a selected case. -/
structure MenuRow (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28) where
  c : Case
  selectedCase : c ∈ cases selected k q
  a : Bucket q
  r : Ticket
  live : caseMass k q lo hi c a r ≠ 0

def MenuRow.arcs {k : Fin 3} {q : ℕ} {lo : 4 ≤ q} {hi : q ≤ 28}
    (row : MenuRow k q lo hi) : Finset Arc :=
  thinned k row.a row.r (failureDate k row.a row.r).val

def MenuRow.length {k : Fin 3} {q : ℕ} {lo : 4 ≤ q} {hi : q ≤ 28}
    (row : MenuRow k q lo hi) (v : Case → Bucket q → Ticket → ℕ) : ℕ :=
  clipped (firstBudget q row.arcs) (menuAt q (v row.c row.a row.r) row.arcs)

/-- A common menu reproduces the effective case lengths exactly when
they agree at all live rows with the same thinned arc set. -/
theorem commonMenu_iff (v : Case → Bucket q → Ticket → ℕ) :
    (∃ menu : Finset Arc → ℕ, ∀ row : MenuRow k q lo hi,
      clipped (firstBudget q row.arcs) (menu row.arcs) = row.length v) ↔
    ∀ row other : MenuRow k q lo hi, row.arcs = other.arcs → row.length v = other.length v := by
  constructor
  · rintro ⟨menu, agreesWithMenu⟩ row other same
    rw [← agreesWithMenu row, ← agreesWithMenu other, same]
  · intro agrees
    let hasRow (A : Finset Arc) := ∃ row : MenuRow k q lo hi, row.arcs = A
    let menu (A : Finset Arc) :=
      if h : hasRow A then (Classical.choose h).length v else 0
    refine ⟨menu, fun row => ?_⟩
    have hit : hasRow row.arcs := ⟨row, rfl⟩
    have same := agrees (Classical.choose hit) row (Classical.choose_spec hit)
    simp only [menu, dif_pos hit, same]
    exact clippedExact (clippedLegal _ _).1 (clippedLegal _ _).2

private theorem menuCaseMass
    (v : Case → Bucket q → Ticket → ℕ) (menu : Finset Arc → ℕ)
    (agreesWithMenu : ∀ row : MenuRow k q lo hi,
      clipped (firstBudget q row.arcs) (menu row.arcs) = row.length v)
    {c : Case} (hc : c ∈ cases selected k q) (a : Bucket q) (r : Ticket) (x : Desc k q)
    (hx : (descKey x).Matches selected k q c) :
    (physicalSource k q lo hi (placement k) menu).family.mass x a r =
      (varyingSource k q lo hi (v c)).family.mass x a r := by
  let S := physicalSource k q lo hi (placement k) menu
  let T := varyingSource k q lo hi (v c)
  let base := ((varyingSource k q lo hi (fun _ _ => 0)).family.data a r).base
  change S.family.mass x a r = T.family.mass x a r
  by_cases hit : caseMass k q lo hi c a r ≠ 0
  · let row : MenuRow k q lo hi := ⟨c, hc, a, r, hit⟩
    have lengthEq := agreesWithMenu row
    have recipeEq : S.get a r = T.get a r := by
      change onTape k a r (placement k a r) menu =
        onTape k a r (placement k a r) (menuAt q (v c a r))
      simp only [MenuRow.arcs, MenuRow.length, row] at lengthEq
      simp only [onTape, lengthEq]
    change (if interiorD k q a r ∧ Helpers.A k q a r then
        ((S.get a r).draw a r hi).mass x else 0) =
      (if interiorD k q a r ∧ Helpers.A k q a r then
        ((T.get a r).draw a r hi).mass x else 0)
    rw [recipeEq]
  · have zero (U : Source k q) (baseEq : (U.family.data a r).base = base) :
        U.family.mass x a r = 0 := by
      by_contra nz
      have event : U.family.E a r := by
        by_contra off
        exact nz (by simp only [Family.mass, if_neg off])
      rw [Family.mass, if_pos event] at nz
      have key := (U.family.data a r).key_of_mass nz
      have matchBase : (descKey base).Matches selected k q c := by
        rwa [key, baseEq] at hx
      exact hit (by
        change interiorD k q a r ∧ Helpers.A k q a r at event
        unfold caseMass Masks.ind
        rw [if_pos ⟨event.1, event.2, matchBase⟩] <;> norm_num)
    rw [zero S rfl, zero T rfl]

private def transportMenuCheck {S T : Source k q} {c : Case} {f : Kernel}
    (massEq : ∀ x : Desc k q, (descKey x).Matches selected k q c → ∀ a r,
      S.family.mass x a r = T.family.mass x a r)
    (check : SourceCheck T c f) : SourceCheck S c f := by
  have sameMembers (u : Program.Trace State 11) : members S.family c u = members T.family c u := rfl
  have matched (u : Program.Trace State 11) (x : Desc k q) (hx : x ∈ members S.family c u) :
      (descKey x).Matches selected k q c := by
    unfold members PathsAt.members Family.toPaths at hx
    exact (mem_filter.mp (mem_filter.mp hx).1).2
  refine ⟨check.p, check.rate, check.w, check.phys, check.H, check.firstDate,
    check.atDate, check.ends, check.pos, check.fit, check.mix, check.nn, ?_,
    check.first, check.other, check.recur, check.eval⟩
  intro u live
  obtain ⟨x, hx, a, r, nz⟩ := live
  have liveT : supported T.family c u := by
    refine ⟨x, ?_, a, r, ?_⟩
    · rwa [← sameMembers u]
    · rwa [← massEq x (matched u x hx) a r]
  obtain ⟨B, fin, ⟨d⟩⟩ := check.slices u liveT
  refine ⟨B, fin, ⟨⟨d.law, d.fit, d.code, ?_⟩⟩⟩
  intro z initial h o
  have sameDraw : splitDraw S.family c u d.code (pairOf (offsets k)) z (initial, o) =
      splitDraw T.family c u d.code (pairOf (offsets k)) z (initial, o) := by
    funext a r
    simp only [splitDraw, sum_filter, ← sameMembers u]
    exact sum_congr rfl fun x hx => by rw [massEq x (matched u x hx) a r]
  rw [sameDraw]
  exact d.price z initial h o

/-- Transfer checked case sources to a single physical source at this load. -/
theorem commonChecks {f : Kernel} (v : Case → Bucket q → Ticket → ℕ)
    (agrees : ∀ row other : MenuRow k q lo hi, row.arcs = other.arcs → row.length v = other.length v)
    (checks : ∀ c ∈ cases selected k q,
      Nonempty (SourceCheck (varyingSource k q lo hi (v c)) c f)) :
    ∃ menu : Finset Arc → ℕ, ∀ c ∈ cases selected k q,
      Nonempty (SourceCheck (physicalSource k q lo hi (placement k) menu) c f) := by
  obtain ⟨menu, agreesWithMenu⟩ := (commonMenu_iff lo hi v).mpr agrees
  refine ⟨menu, fun c hc => ?_⟩
  obtain ⟨check⟩ := checks c hc
  exact ⟨transportMenuCheck (fun x hx a r => menuCaseMass lo hi v menu agreesWithMenu hc a r x hx) check⟩

#print axioms commonChecks

#print axioms baseFixed
#print axioms caseBound
#print axioms casePositive
#print axioms caseCover
#print axioms menuPair
#print axioms varyingJoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
