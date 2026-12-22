import Uniform2754ChainRimBoard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]

open Signed Wide.History2754.Witness.Repeated
variable {g : H → Status} {r : H → Choice} {b : H → Run}
  {D : Type} [Fintype D] [DecidableEq D] {A Z : Chart}



def unitsAt (d : Fin 4) : Status → ℕ
  | .released a _ r m => if poolBase d ≤ a then
      if r = 4 ∧ m = true then 8 else if r = 2 ∧ m = true then 4 else 2
    else 1
  | _ => 1

def charge (g : H → Status) (r : H → Choice) (b : H → Run) (d : Fin 4)
    (j : ↥(Assignment.common r b)) := (unitsAt d (g j.val) : ℚ) / 2048

theorem activeStart {u : ℕ} (hu : Width u) (dom : Paired.History2754Arrival.domain 7 g)
    (h : Clear g r b) (d : Fin 4) (n : ↥(Assignment.common r b)) :
    startsAt u (g n.val) d (charge g r b d n) := by
  intro w i k lo hi depth
  have p := startAge (b:=w) hu (show 28 ≤ i by omega) hi depth (g n.val)
  have quiet : (g n.val).live ≠ true := by
    have t : (status g r b n.val).live ≠ true := h _ (commonSub _ _ n.property)
    rwa [commonStatus g n.property] at t
  unfold charge
  cases z : g n.val with
  | centered => exact (quiet (by rw [z];rfl)).elim
  | pending => rw [z] at p; exact p
  | released a t l m =>
    have s := dom n.val
    rw [z] at s p
    have ht : t < 4 := s.2.1
    rw [unitsAt]
    split
    · refine p.trans ((releaseAll s.2.2.1).trans ?_)
      split_ifs <;> norm_num
    refine p.trans ((normalBound s.2.2.1 ?_).trans ?_)
    · unfold poolBase at *
      split_ifs at * <;> omega
    norm_num

section
variable {N : Type} [DecidableEq N]
def classes (f : N → ℚ) (z : N → ℕ) (U : Finset N) (keys : List (ℚ × ℕ)) :=
  keys.map fun k =>
    Assignment.Block.mk (U.filter fun n => (f n,z n) = k).card k.1 k.2

theorem classify (f : N → ℚ) (z : N → ℕ) (U : Finset N) (keys : List (ℚ × ℕ))
    (nd : keys.Nodup) (total : ∀ n ∈ U,(f n,z n) ∈ keys) :
    Assignment.Partition f z U (classes f z U keys) := by
  induction keys generalizing U with
  | nil =>
    have empty : U = ∅ := eq_empty_iff_forall_notMem.mpr (fun n hn => by simpa using total n hn)
    rw [empty]
    exact .empty
  | cons k ks ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
    let X := U.filter fun n => (f n,z n) = k
    let Y := U.filter fun n => (f n,z n) ≠ k
    have sub : ∀ n ∈ Y,(f n,z n) ∈ ks := by
      intro n hn
      obtain ⟨h,e⟩ := mem_filter.mp hn
      exact (List.mem_cons.mp (total n h)).resolve_left e
    have tail := ih Y nd sub
    have eq : classes f z Y ks = classes f z U ks := by
      apply List.map_congr_left
      intro p hp
      have sep : p ≠ k := fun t => miss (t ▸ hp)
      have a : (Y.filter fun n => (f n,z n) = p) = (U.filter fun n => (f n,z n) = p) := by
        ext n
        simp only [Y,mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ sep⟩,h.2⟩⟩
      rw [a]
    rw [eq] at tail
    have join : X ∪ Y = U := by ext; simp [X,Y];tauto
    have apart : Disjoint X Y := disjoint_left.mpr fun n nx ny => (mem_filter.mp ny).2 (mem_filter.mp nx).2
    have out := Assignment.Partition.step (u:=k.1) (l:=k.2) apart
      (fun _ h => congrArg Prod.fst (mem_filter.mp h).2)
      (fun _ h => congrArg Prod.snd (mem_filter.mp h).2) tail
    rw [join] at out
    exact out
end

def keys : List (ℚ × ℕ) :=
  [(1/2048,0),(1/2048,1),(2/2048,0),(2/2048,1),(4/2048,0),(4/2048,1),(8/2048,0),(8/2048,1)]

def buckets (h : Clear g r b) (d : Fin 4) :=
  classes (charge g r b d) (zFlag h) univ keys

theorem partition (h : Clear g r b) (d : Fin 4) :
    Assignment.Partition (charge g r b d) (zFlag h) univ (buckets h d) := by
  refine classify _ _ _ _ (by decide +kernel) ?_
  intro n _
  have a : unitsAt d (g n.val) ∈ [1,2,4,8] := by
    cases g n.val <;> simp only [unitsAt] <;> (try split_ifs) <;> decide
  have z : zFlag h n ∈ [0,1] := by unfold zFlag high; split <;> decide
  have ok : ∀ x ∈ [1,2,4,8],∀ y ∈ [0,1],((x:ℕ)/ (2048:ℚ),y) ∈ keys := by
    intro x hx y hy; simp at hx hy; rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl <;> decide +kernel
  exact ok _ a _ z

#print axioms activeStart
#print axioms partition
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]

open Signed
variable {g : H → Status} {r : H → Choice} {b : H → Run}
  {D : Type} [Fintype D] [DecidableEq D] {A Z : Chart}



def Priced (h : Clear g r b) (d : Fin 4) (m : Mask) (s : Selection)
    (f : Mask → ℚ) (n w : ℕ) :=
  ∃ P Q : Board H,
    (∀ x (t : Scored H) tag,Tags t tag → ∀ a z,EligibleCharts (b:=b) d m x a z →
      Calculated (g:=g) (r:=r) (b:=b) (buckets h d) w a z (plainCosts (a:=t) d a tag) (P x t a z) ∧
      Calculated (g:=g) (r:=r) (b:=b) (buckets h d) w a z (shiftCosts (a:=t) d a tag) (Q x t a z)) ∧
    ∀ x,atRow n d m r b s P Q x ≤ max 0 (f (maskOf 8 (Choice.plain ∘ b) x))

variable {u n : ℕ} {d : Fin 4} {m : Mask} {s : Selection} {f : Mask → ℚ}

theorem assessed [Fact _root_.Uniform2754.WarmReplay] (hu : Width u) (dom : Paired.History2754Arrival.domain 7 g)
    (size : Fintype.card H ≤ 28) (h : Clear g r b) (w : ℕ)
    (fresh0 : ∀ j ∈ Assignment.extra r b,∀ t : Wide.Ticket,
      t.rate u 8 (status g r b j) ≤ (slotUnits w t : ℚ) / 2048)
    (paid : Priced h d m s f n w) :
    Tariffs u n d m g r b s f := by
  obtain ⟨P,Q,checks,row⟩ := paid
  exact chartRecover h (charge g r b d) (buckets h d) w (activeStart hu dom h d)
    (fun _ => by unfold charge;positivity) (ChainRim.partition h d) fresh0 size P Q checks row

theorem paidDuty [Fact _root_.Uniform2754.WarmReplay] (hu : Width u) (dom : Paired.History2754Arrival.domain 7 g)
    (size : Fintype.card H ≤ 28) (dom' : Paired.History2754Arrival.domain 8 (afterwards 7 g defer r))
    (hb : b ∈ Wide.available u 8 (afterwards 7 g defer r))
    (paid : Priced (clearLast hb) d m s f n 4) :
    Tariffs u n d m g r b s f :=
  assessed hu dom size (clearLast hb) 4 (fun _ hj => dutySlot hu dom' hb hj) paid

theorem paidPlain [Fact _root_.Uniform2754.WarmReplay] (hu : Width u) (dom : Well 7 g)
    (size : Fintype.card H ≤ 28) {p : H → Run} (hr : p ∈ Wide.available u 7 g)
    (hb : b ∈ Wide.available u 8 (Cohorts.moved 7 g p))
    (paid : Priced (clearLast (r:=Choice.plain ∘ p) hb) d m s f n 2) :
    Tariffs u n d m g (Choice.plain ∘ p) b s f :=
  assessed hu dom.ready size (clearLast hb) 2 (fun _ hj => directSlot dom hr hb hj hu) paid

def Arithmetic (choose : Guide) (Y : Band → Tables) :=
  ∀ j : Band, j.val < 3 → ∀ i n, 3 ≤ n → n ≤ 28 → ∀ d : Fin 4,
  let u := Event.width i
  ∀ (a : ℕ) (g : Fin n → Status),Well 7 g → ∀ m ∈ Bands.first d,∀ r ∈ Wide.available u 7 g,
    0 < Bands.transition g u 7 m r → Bands.activations g r < 26 →
    ∀ z,∀ hz : z ∈ Wide.available u 8 (Bands.Cohorts.moved 7 g r),Bands.activations (Bands.Cohorts.moved 7 g r) z < 26 →
      0 < (∏ x,Wide.fee u 8 (Bands.Cohorts.moved 7 g r x) (z x)) →
      Bands.tag false ∅ (max (max a (Bands.activations g r)) (Bands.activations (Bands.Cohorts.moved 7 g r) z)) = j →
      Priced (clearLast (r:=Choice.plain ∘ r) hz) d m (choose i n d m g (Choice.plain ∘ r) z)
        (fun v => Bands.Cohorts.profile z (Bands.Cohorts.moved 7 g r) (Bands.Cohorts.lookup g r m (Y j i n d) v)) n 2

theorem directByPrice [Fact _root_.Uniform2754.WarmReplay] {choose : Guide} {Y : Band → Tables} (h : Arithmetic choose Y) :
    Bands.Cohorts.ChainRim.Direct choose Y := by
  intro j hj i n lo hi d a g well m hm r hr tr act z hz endA pay tagOk
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  exact paidPlain hu well (by simpa using hi) hr hz
    (h j hj i n lo hi d a g well m hm r hr tr act z hz endA pay tagOk)

#print axioms directByPrice
#print axioms paidDuty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
