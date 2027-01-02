import Uniform2752InteriorParamFields
import Uniform2752InteriorParamFamily
import Alias29ContactsKeys
import Uniform2752InteriorParamComplete
import Uniform2752InteriorParamSource
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
noncomputable section
open Finset Bands Bands.Arrival
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {k : Fin 3} {q : ℕ} {F : Family k q} {c : Case}
    {u : Program.Trace State 11} {x : Desc k q} {a : Bucket q} {r : Ticket}
variable {B : Fin 11 → Type} [∀ i, Fintype (B i)]
    {g : ℕ → ℚ} {w : ℕ → State → State → ℚ}

def finalState (u : Program.Trace State 11) := vert u.1 u.2 (Fin.last 11)

def guardStrings (fields : DrawBounds F) (live : supported F c u)
    (offset : Bucket q → Ticket → Fin q → Fin 6)
    (law : ∀ i, StringLaw (B i))
    (fit : ∀ i, (law i).price ≤ rowWeight u (program (16*2^k.val) q (guardRate g) w) i)
    (code : Desc k q → Bucket q → Ticket → ∀ i, B i)
    (price : ∀ z : ∀ i, B i, ∀ S ∈ powersetCard u.1.2.2.1.val (univ : Finset (Fin q)),
      ∀ o : Offsets, ∃ cost,
        TokenSlice k (splitDraw F c u code (pairOf offset) z (S,o)) cost ∧
        cost ≤ ((16*2^k.val-1 : ℕ) : ℚ)^(q-u.1.2.2.1.val) *
          guardCost (g (finalState u).2.1.val) (finalState u).2.2.1.val o *
            ∏ i, (law i).weight (z i)) :
    StringData F c u (16*2^k.val) (guardRate g) w B Offsets where
  law := law
  fit := fit
  code := code
  pair := pairOf offset
  guards := univ
  weight := guardCost (g (finalState u).2.1.val) (finalState u).2.2.1.val
  guardCap := guard_fit g _ (terminal_good fields live)
  into _ mem _ _ nz := pair_mem fields offset mem nz
  price z x hx := price z x.1 (mem_product.mp hx).1 x.2

theorem guardRate_nonneg (pos : ∀ f, 0 ≤ g f) (f n : ℕ) : 0 ≤ guardRate g f n := by
  unfold guardRate
  refine sum_nonneg fun h _ => mul_nonneg (Nat.cast_nonneg _) ?_
  unfold guardUnit
  exact div_nonneg (pow_nonneg (pos f) _) (by positivity)

theorem guardedStep (pos : ∀ f, 0 ≤ g f) (nn : ∀ b s x, b < 11 → 0 ≤ w b s x)
    (data : ∀ v : Program.Trace State 11, supported F c v →
      ∃ (A : Fin 11 → Type) (_ : ∀ i, Fintype (A i)),
        Nonempty (StringData F c v (16*2^k.val) (guardRate g) w A Offsets))
    (v : Program.Trace State 11) :
    (∑ t ∈ F.toPaths.members selected c with trace c t = v, fee F t) ≤
      (program (16*2^k.val) q (guardRate g) w).charge v := by
  refine stepE (guardRate_nonneg pos) nn (rowsAtStrings ?_) v
  intro t live
  obtain ⟨A,fin,d⟩ := data t live
  exact ⟨A,fin,Offsets,d⟩
end
noncomputable section
open Finset Contacts Contacts.GuardMask Paths Batch Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

theorem activeMask {H : Type} {m : H → ℕ} {l : List H} {i : ℕ}
    (ok : score m i l = 1) : ∀ x ∈ l, m x ≠ 0 := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    rw [score] at ok
    split at ok
    · contradiction
    rename_i grow
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · intro zero
      exact grow (by simp [zero])
    · exact ih ok y h

variable {k : Fin 3} {q : ℕ} {a : Bucket q} {r : Ticket} {x : Desc k q}

def endPos (k : Fin 3) (r : Ticket) := (Event.path k r).site 44
def endMask (k : Fin 3) (r x : Ticket) := mask (Event.terminal k x) (Event.terminal k r)
def offsets (k : Fin 3) (a : Bucket q) (r : Ticket) (i : Fin q) : Fin 6 :=
  if h : ∃ d : Fin 6, endPos k r + distance6 d = endPos k (a i) then h.choose else 0

theorem located (i : Fin q) (out : i ∉ centersAt k a r 44) (active : endMask k r (a i) ≠ 0) :
    endPos k r + distance6 (offsets k a r i) = endPos k (a i) := by
  have ne : endPos k (a i) ≠ endPos k r := fun eq =>
    out (mem_filter.mpr ⟨mem_univ _,congrArg Fin.val eq⟩)
  have aff : Affects (Event.terminal k (a i)) (Event.terminal k r) := by
    by_contra no
    exact active ((mask_eq_zero_iff _ _).mpr no)
  have loc := PhysicalRanks.loc ne (touchSupport (affectsTouch aff))
  obtain ⟨d,hd,eq⟩ := mem_image.mp loc
  have existsIndex : ∃ j : Fin 6, distance6 j = d := by
    simp only [PhysicalRanks.shifts,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  obtain ⟨j,rfl⟩ := existsIndex
  have present : ∃ z, endPos k r + distance6 z = endPos k (a i) := ⟨j,eq⟩
  rw [offsets,dif_pos present]
  exact present.choose_spec

namespace Source
variable {S : Source k q}

theorem paidOrder (nz : S.family.mass x a r ≠ 0) :
    Guard (Event.terminal k ∘ a) (Event.terminal k r) ∧
      orderMass (guardMin (Event.terminal k ∘ a) (Event.terminal k r)
        (centersAt k a r 44).toList) x.guardPerm ≠ 0 := by
  unfold Family.mass at nz
  split at nz
  · rename_i event
    refine ⟨(S.facts a r event.1 event.2).deep.1.2,?_⟩
    obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero nz
    have eq : fill (S.family.data a r).base (S.family.data a r).wit p = x := by
      by_contra no
      exact hp (if_neg no)
    rw [if_pos eq] at hp
    rw [← eq]
    unfold DrawData.weight at hp
    exact right_ne_zero_of_mul hp
  · exact (nz rfl).elim

theorem supportedOffset (nz : S.family.mass x a r ≠ 0)
    (i : Fin q) (mem : i ∈ x.guardPerm.toList) :
    endPos k r + distance6 (offsets k a r i) = endPos k (a i) := by
  obtain ⟨g,paid⟩ := paidOrder nz
  have grow := guardGrowth _ _ g _ paid
  refine located i ?_ (activeMask grow i mem)
  have valid := (guardMin_card _ _ (C := (centersAt k a r 44).toList) g).1
  unfold orderMass at paid
  split at paid
  · rename_i h
    rw [InjTuple.toList,List.mem_ofFn] at mem
    obtain ⟨j,rfl⟩ := mem
    exact fun hi => (mem_filter.mp valid).2.1 _ (h.2 j) (mem_toList.mpr hi)
  · exact (paid rfl).elim

end Source
end
noncomputable section
open Finset Bands Bands.Arrival
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Bands.Boundary Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
variable {k : Fin 3} {q : ℕ} {c : Case} {f : Kernel}
    {g : ℕ → ℚ} {w : ℕ → State → State → ℚ}

structure Quoted (S : Source k q) (c : Case) (u : Program.Trace State 11)
    (g : ℕ → ℚ) (w : ℕ → State → State → ℚ)
    (B : Fin 11 → Type) [∀ i, Fintype (B i)] where
  law : ∀ i, StringLaw (B i)
  fit : ∀ i, (law i).price ≤ rowWeight u (program (16*2^k.val) q (guardRate g) w) i
  code : Desc k q → Bucket q → Ticket → ∀ i, B i
  price : ∀ z : ∀ i, B i, ∀ initial ∈ powersetCard u.1.2.2.1.val (univ : Finset (Fin q)),
        ∀ o : Offsets, ∃ cost,
          TokenSlice k (splitDraw S.family c u code (pairOf (offsets k)) z (initial,o)) cost ∧
          cost ≤ ((16*2^k.val-1 : ℕ) : ℚ)^(q-u.1.2.2.1.val) *
            guardCost (g (finalState u).2.1.val) (finalState u).2.2.1.val o *
              ∏ i, (law i).weight (z i)

theorem sourceSlices {S : Source k q} {u : Program.Trace State 11}
    (live : supported S.family c u) {B : Fin 11 → Type} [∀ i, Fintype (B i)]
    (d : Quoted S c u g w B) :
    Nonempty (Slices S.family c (program (16*2^k.val) q (guardRate g) w) u B
      (Finset (Fin q) × Offsets)) :=
  ⟨((guardStrings (g := g) (w := w) S.bounds live (offsets k) d.law d.fit d.code d.price).rows live).toSlices⟩

structure SourceCheck (S : Source k q) (c : Case) (f : Kernel) where
  p : Inputs
  rate : ℕ → ℚ
  w : ℕ → State → State → ℚ
  phys : PhysicalRow
  H : ℕ → ℕ → ℕ → ℚ
  firstDate : Fin 11
  atDate : firstDate.val = c.2.2 / 4
  ends : Ends (16*2^k.val) q p (guardRate rate)
  pos : ∀ a, 0 ≤ rate a
  fit : EntryFit p.den p.blocks phys
  mix : MixFit p.front p.blocks H
  nn : ∀ b s x, b < 11 → 0 ≤ w b s x
  slices : ∀ u : Program.Trace State 11, supported S.family c u →
    ∃ (B : Fin 11 → Type) (_ : ∀ i, Fintype (B i)),
      Nonempty (Quoted S c u rate w B)
  first : ∀ s, PhysicalDate phys H p
    (scaled (program (16*2^k.val) q (guardRate rate) w) firstDate handoff) addr firstDate.val s
  other : ∀ b, b < 11 → b ≠ firstDate.val → ∀ s,
    PhysicalDate phys H p (program (16*2^k.val) q (guardRate rate) w) addr b s
  recur : RecurTarget p.den p.front p.T0 p.T4 p.blocks p.initial
  eval : p.roundedValue = some (f k q c (previous k q c))

theorem SourceCheck.bound {S : Source k q} (d : SourceCheck S c f) :
    avg (fun b => avg (S.family.toPaths.sched selected c b)) ≤ handoff * kernelCost f k q c := by
  have cert : Certificate S.family c f := by
    refine ⟨d.p,guardRate d.rate,d.w,d.phys,d.H,d.firstDate,d.atDate,d.ends,
      guardRate_nonneg d.pos,d.fit,d.mix,d.nn,?_,d.first,d.other,d.recur,d.eval⟩
    intro u live
    obtain ⟨B,fin,⟨x⟩⟩ := d.slices u live
    exact ⟨B,fin,Finset (Fin q) × Offsets,sourceSlices live x⟩
  exact cert.bound S.size
end
noncomputable section
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {f : Kernel} {cs : Fin 3 → ℕ → ℕ}

def exactPair (f : Kernel) (k : Fin 3) (q : ℕ) :=
  W k q * ((pairY f k q : ℚ) / ((16 * 2^k.val : ℚ)^q * 2^200))

def exactSum (f : Kernel) :=
  ∑ k : Fin 3, ∑ i : Fin 28, if 4 ≤ i.val+1 then exactPair f k (i.val+1) else 0

theorem unroundedPair
    (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val + 1)
    (S : Source k (i.val+1))
    (cert : ∀ c ∈ cases selected k (i.val+1), Nonempty (SourceCheck S c f)) :
    W k (i.val+1) * prob (i.val+1) (fun a r =>
      interiorD k (i.val+1) a r ∧ Helpers.A k (i.val+1) a r) ≤ handoff * exactPair f k (i.val+1) := by
  let q := i.val+1
  let s := S.family.toPaths.sched selected
  have h : prob q (fun a r => interiorD k q a r ∧ Helpers.A k q a r) ≤
      ∑ c ∈ cases selected k q, avg (fun a => avg (s c a)) := by
    unfold prob
    rw [← avg_fsum]
    refine avgMono fun a => ?_
    rw [← avg_fsum]
    refine avgMono fun r => ?_
    unfold Masks.ind
    split_ifs with hE
    · exact S.family.toPaths.dom selected (Nat.succ_pos _) a r
        (S.covers hE.1 hE.2)
    · exact sum_nonneg fun c _ => S.family.toPaths.nonneg selected c a r
  rw [exactPair,mul_left_comm handoff]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (W_nonneg k q)
  rw [pairY,Nat.cast_sum,Finset.sum_div,Finset.mul_sum]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨d⟩ := cert c hc
  exact d.bound

theorem physicalPair (wt : PairBound f cs)
    (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val + 1)
    (S : Source k (i.val+1))
    (cert : ∀ c ∈ cases selected k (i.val+1), Nonempty (SourceCheck S c f)) :
    W k (i.val+1) * prob (i.val+1) (fun a r =>
      interiorD k (i.val+1) a r ∧ Helpers.A k (i.val+1) a r) ≤ handoff * cs k (i.val+1) := by
  exact (unroundedPair k i lo S cert).trans
    (mul_le_mul_of_nonneg_left (wt k _ lo i.isLt) (by norm_num [handoff]))

theorem headroom (n : ℕ) :
    (3752528 : ℚ) + handoff * n ≤ 4271 * 2^19 ↔ n ≤ 2226783148 := by
  unfold handoff
  constructor
  · intro h
    by_contra bad
    have big : (2226783149 : ℚ) ≤ n := by exact_mod_cast (show 2226783149 ≤ n by omega)
    linarith only [big,h]
  · intro h
    have small : (n : ℚ) ≤ 2226783148 := by exact_mod_cast h
    linarith only [small]

theorem exactTotal (price : 257 * exactSum f ≤ 572283269120) :
    (∑ k : Fin 3, ∑ i : Fin 28, if 4 ≤ i.val+1 then
      (spillTicks k (i.val+1) : ℚ) + handoff * exactPair f k (i.val+1) else 0) ≤
      4271 * 2^19 := by
  have eq : (∑ k : Fin 3, ∑ i : Fin 28, if 4 ≤ i.val+1 then
      (spillTicks k (i.val+1) : ℚ) + handoff * exactPair f k (i.val+1) else 0) =
      (tickSum spillTicks : ℚ) + handoff * exactSum f := by
    simp only [tickSum,exactSum,Nat.cast_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    split <;> simp
  have sp : tickSum spillTicks = 3752528 := spill_ceil_sum
  rw [eq,sp,handoff]
  linarith only [price]

theorem physicalJoint (data : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val+1 →
    ∃ S : Source k (i.val+1), ∀ c ∈ cases selected k (i.val+1), Nonempty (SourceCheck S c f))
    (wt : PairBound f cs) (total : tickSum cs ≤ 2220768243) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 := by
  have bound := joint_of_rows Helpers.A Helpers.B₁ Helpers.B₂ Helpers.B₃ Helpers.B₄
    Helpers.h₁ Helpers.h₂ Helpers.h₃ Helpers.h₄ Helpers.cover
    (fun k q => (spillTicks k q : ℚ)) (fun k q => handoff * cs k q)
    spill_ceil (fun k i lo => by
      obtain ⟨S,cert⟩ := data k i lo
      exact physicalPair wt k i lo S cert) (tick_total total)
  linarith only [bound]

theorem unroundedJoint (data : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val+1 →
    ∃ S : Source k (i.val+1), ∀ c ∈ cases selected k (i.val+1), Nonempty (SourceCheck S c f))
    (price : 257 * exactSum f ≤ 572283269120) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 := by
  have bound := joint_of_rows Helpers.A Helpers.B₁ Helpers.B₂ Helpers.B₃ Helpers.B₄
    Helpers.h₁ Helpers.h₂ Helpers.h₃ Helpers.h₄ Helpers.cover
    (fun k q => (spillTicks k q : ℚ)) (fun k q => handoff * exactPair f k q)
    spill_ceil (fun k i lo => by
      obtain ⟨S,cert⟩ := data k i lo
      exact unroundedPair k i lo S cert) (exactTotal price)
  linarith only [bound]
end
noncomputable section
open Finset Bands Contacts Paths Batch Contacts.Sieve.Large
open Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem completeAtLoad (q : ℕ) : CompleteAt q :=
  fun _ _ => Sieve.Later.TariffKeys.completeEverywhere _ _ _

def physicalSource (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (place : Bucket q → Ticket → Placement q) (menu : Finset Arc → ℕ) :=
  tapeSource k lo hi (completeAtLoad q) place menu

theorem integrated {f : Kernel}
    (data : ∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28),
      ∃ (place : Bucket q → Ticket → Placement q) (menu : Finset Arc → ℕ),
        ∀ c ∈ cases selected k q, Nonempty (SourceCheck (physicalSource k q lo hi place menu) c f))
    (price : 257 * exactSum f ≤ 572283269120) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 := by
  refine unroundedJoint ?_ price
  intro k i lo
  obtain ⟨place,menu,cert⟩ := data k (i.val+1) lo i.isLt
  exact ⟨physicalSource k _ lo i.isLt place menu,cert⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
