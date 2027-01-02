import Uniform2752InteriorJointTripleWindow

/-! JointArrivalStart2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Boundary Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000
noncomputable section
variable {k : Fin 3} {q : ℕ}
open Contacts.Cover Contacts.Sieve.Large
open _root_.Alias29.Digest (Ticket)
theorem forcedChange (x : Desc k q) (b : Nat) (h : 6 < (change x b).val) :
    ∃ t i, x.compulsoryArr = some (t,i) ∧ codeDay x.date.val (change x b).val = t.val := by
  unfold change at h ⊢
  dsimp only at h ⊢
  split
  · rename_i hb
    rw [if_pos hb] at h
    cases hc : x.compulsoryArr with
    | none =>
      rw [hc] at h
      simp only at h
      split at h <;> simp only [Fin.val_zero] at h <;> omega
    | some p =>
      obtain ⟨t,i⟩ := p
      rw [hc] at h
      refine ⟨t,i,rfl,?_⟩
      simp only at h ⊢
      split at h
      · rename_i he
        rw [dif_pos he]
        unfold codeDay
        dsimp only
        split <;> omega
      · contradiction
  · rename_i hb
    simp [hb] at h
#print axioms forcedChange

open InteriorFold.Helpers in
theorem arrivalStart (r x : Ticket) (t : ℕ) (h : ArrivesAt k r x t) : 7 ≤ k.val+t := by
  by_contra early
  have width : 16 * 2^k.val * 2^t ≤ 1024 := by
    rw [width_pow]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 4+k.val+t ≤ 10 by omega)
  have hx := site_lt k x t
  have hr := site_lt k r t
  have bit : (Event.turn r t).toNat ≤ 1 := by cases Event.turn r t <;> decide
  have e := h.1
  unfold arrivalSite at e
  rw [Nat.mod_eq_of_lt (by omega)] at e
  omega

private theorem placementStart (a : Bucket q) (r : Ticket) (L : Placement q)
    (s : shared k a r L) (u : Fin 44) (i : Fin q) (h : L.forced = some (u,i)) :
    7 ≤ k.val+u.val := by
  rcases s with ⟨rfl,_⟩ | ⟨x,l,_,_,_,branches⟩
  · simp [plain] at h
  rcases branches with ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,t,_,rfl⟩
  · simp [plain] at h
  try simp only at h
  split at h
  · have eq : t = u := congrArg Prod.fst (Option.some.inj h)
    subst u
    exact arrivalStart r (a l) t.val (by assumption)
  · contradiction

theorem forcedStart (lo : 4 ≤ q) (hi : q ≤ 28) (v : Bucket q → Ticket → ℕ)
    (x : Desc k q) (a : Bucket q) (r : Ticket) (b : ℕ)
    (nz : (varyingSource k q lo hi v).family.mass x a r ≠ 0)
    (big : 6 < (change x b).val) : 7 ≤ k.val + codeDay x.date.val (change x b).val := by
  let S := varyingSource k q lo hi v
  let D := S.family.data a r
  have ev : S.family.E a r := by
    by_contra h
    exact nz (if_neg h)
  have actual : D.mass x ≠ 0 := by
    change S.family.mass x a r ≠ 0 at nz
    rw [Family.mass,if_pos ev] at nz
    exact nz
  obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero actual
  have eq : fill D.base D.wit p = x := by
    by_contra h
    exact hp (if_neg h)
  subst x
  obtain ⟨u,i,hu,e⟩ := forcedChange (fill D.base D.wit p) b big
  rw [e]
  exact placementStart a r (placement k a r) (placed ev.1) u i hu

def ForcedOps (k : Fin 3) (l : Ledger) : Prop :=
  ∀ t < 44, 7 ≤ k.val+t → ∀ f ∈ labels (t/4), (l.ops (t/4) f).forced (t%4) ≠ none

theorem liveWindow (lo : 4 ≤ q) (hi : q ≤ 28) (v : Bucket q → Ticket → ℕ)
    (c : Case) (l : Ledger) (ops : ForcedOps k l) (b : ℕ) (s x : State)
    (live : EdgeLive (supported (varyingSource k q lo hi v).family c) b s x)
    (nz : (addr b s).change ≠ 0) :
    InWindow c.2.2 (addr b s).change c (l.data q c) := by
  obtain ⟨hj,upper⟩ := liveDisplacement lo hi v c b s x live nz
  refine ⟨upper,?_⟩
  intro big f hf
  have small : codeDay c.2.2 (addr b s).change < 44 := by split at upper <;> omega
  unfold Ledger.data Dated.fill Ledger.base at hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hg
  refine ops _ small ?_ n hn
  obtain ⟨t,ht,i,rfl,rfl,rfl⟩ := live
  obtain ⟨y,hy,a,r,hm⟩ := ht
  obtain ⟨member,eq⟩ := mem_filter.mp hy
  have date : c.2.2 = y.date.val := (mem_filter.mp member).2.2.1
  subst t
  have key : (addr i.val (enter (trace c y) i)).change = (change y i.val).val := by
    unfold addr
    rw [if_neg (by omega)]
    exact congrArg Fin.val (trace_vertex y c i.castSucc).1
  rw [key] at big ⊢
  rw [date]
  exact forcedStart lo hi v y a r i.val hm big

#print axioms arrivalStart
#print axioms forcedStart
#print axioms liveWindow
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
