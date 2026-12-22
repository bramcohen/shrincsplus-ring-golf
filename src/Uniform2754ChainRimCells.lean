import Uniform2754ChainRimRun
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


namespace PackedRow
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}


open Wide.History2754.Draws

variable {h : Clear g r b}

def exactPrices (h : Clear g r b) (d : Fin 4) : Prices h d where
  payment := charge g r b d
  covers := fun _ => le_rfl
  cs := classes (charge g r b d) (fun n => aged g r b (pool h n)) univ keys
  partitioned := by
    refine classify _ _ _ _ (by decide +kernel) ?_
    intro n _
    have a : unitsAt d (g n.val) ∈ [1,2,4,8] := by
      cases g n.val <;> simp only [unitsAt] <;> (try split_ifs) <;> decide
    have z : aged g r b (pool h n) ∈ [0,1] := by
      unfold aged
      split
      · decide
      unfold high
      split <;> decide
    have ok : ∀ x ∈ [1,2,4,8],∀ y ∈ [0,1],((x:ℕ)/ (2048:ℚ),y) ∈ keys := by
      intro x hx y hy
      simp at hx hy
      rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl <;> decide +kernel
    exact ok _ a _ z

structure Cell where
  ctx : Context
  limit : ℕ
  withheldCount : ℕ
  debits : Fin 4 → ℕ

def Cell.bill (c : Cell) (q : ℕ) (d : Fin 4) (m v : Mask) (s : Selection) :=
  run c.ctx q c.limit c.withheldCount c.debits d m v s

def physical (p : Prices h d) (q w : ℕ) : Cell :=
  ⟨p.ctx w,fineLimit b,∑ j,withheld d (r j),fun i => laterDue q (Ordinary2754.cap q) i r⟩

def Check (q : ℕ) (d : Fin 4) (m : Mask) (s : Selection) (f : Mask → ℚ) (c : Cell) :=
  ∀ v,c.bill q d m v s ≤ max 0 (f v)

theorem dutyCell [Fact _root_.Uniform2754.WarmReplay] {q : ℕ} {m : Mask} {s : Selection} {f : Mask → ℚ}
    (hu : Width u) (dom : Paired.History2754Arrival.domain 7 g)
    (size : Fintype.card H ≤ 28) (dom' : Paired.History2754Arrival.domain 8 (afterwards 7 g defer r))
    (hb : b ∈ Wide.available u 8 (afterwards 7 g defer r))
    (p : Prices (clearLast hb) d)
    (paid : Check q d m s f (physical p q 4)) :
    Tariffs u q d m g r b s f :=
  tariffsFromRun p hu dom size (w:=4) (fun _ hj => dutySlot hu dom' hb hj) paid

def CellArithmetic (choose : Guide) (Y : Band → Tables) :=
  ∀ j : Band, j.val < 3 → ∀ i n, 3 ≤ n → n ≤ 28 → ∀ d : Fin 4,
  let u := Event.width i
  ∀ (a : ℕ) (g : Fin n → Status),Well 7 g → ∀ m ∈ Bands.first d,∀ r ∈ Wide.available u 7 g,
    0 < Bands.transition g u 7 m r → Bands.activations g r < 26 →
    ∀ z,∀ hz : z ∈ Wide.available u 8 (Bands.Cohorts.moved 7 g r),Bands.activations (Bands.Cohorts.moved 7 g r) z < 26 →
      0 < (∏ x,Wide.fee u 8 (Bands.Cohorts.moved 7 g r x) (z x)) →
      Bands.tag false ∅ (max (max a (Bands.activations g r)) (Bands.activations (Bands.Cohorts.moved 7 g r) z)) = j →
      Check n d m (choose i n d m g (Choice.plain ∘ r) z)
        (fun v => Bands.Cohorts.profile z (Bands.Cohorts.moved 7 g r) (Bands.Cohorts.lookup g r m (Y j i n d) v))
        (physical (exactPrices (clearLast (r:=Choice.plain ∘ r) hz) d) n 2)

theorem directByCell [Fact _root_.Uniform2754.WarmReplay] {choose : Guide} {Y : Band → Tables} (h : CellArithmetic choose Y) :
    Bands.Cohorts.ChainRim.Direct choose Y := by
  intro j hj i n lo hi d a g well m hm r hr tr act z hz endA pay tagOk
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  exact tariffsFromRun (exactPrices (clearLast (r:=Choice.plain ∘ r) hz) d) hu well.ready
    (by simpa using hi) (w:=2) (fun _ hx => directSlot well hr hz hx hu)
    (h j hj i n lo hi d a g well m hm r hr tr act z hz endA pay tagOk)


#print axioms dutyCell
#print axioms directByCell
end PackedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
