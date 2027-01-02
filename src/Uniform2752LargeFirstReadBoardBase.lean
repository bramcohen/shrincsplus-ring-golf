import Uniform2752LargeFirstReadRowTie
import Uniform2752LargeFirstReadLift
import Uniform2752LargeFirstReadEmbed
import Uniform2752LargeSweepFlat
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {G F N I : Type} {q h : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
  {S : Finset (Fin q)} {c : Change} {x : p.History k t c}

namespace Reads
variable [Fintype G] [Fintype F] [Fintype N] [DecidableEq G] [DecidableEq F] [DecidableEq N]
    (b : p.Reads k t r S c x I (Observations G F h) N)

def rowNumber := stableOrder (fun v => priority (b.loc v)) rowTie

def firstRank (g : G → Interval) (z : G) :=
  (beforeSet (localKey (fun a => priority (g a))) univ z).card

theorem reserved_first (g : G → Interval) (eq : ∀ a, b.point (.inl a) = g a) (z : G) :
    (reserved b.rowNumber (firstGroup G F h) (.inl z)).card = firstRank g z := by
  let i : G → Visits t c (Observations G F h) N := fun a => .inl (.inl a)
  have inj : Function.Injective i := fun _ _ e => Sum.inl.inj (Sum.inl.inj e)
  rw [reserved,if_pos (show Sum.inl z ∈ firstGroup G F h from mem_image_of_mem _ (mem_univ _)),
    firstGroup,image_image]
  exact local_before (fun v => priority (b.loc v)) rowTie i (fun a => priority (g a))
    (fun a => congrArg priority (eq a)) (fun _ => rfl) inj univ z

def runGroup (t : Timeline) (c : Change) (z : Fin 11) : Finset (Runs t c) :=
  univ.image (fun i => Sum.inl ⟨z,i⟩) ∪ univ.image (fun a => Sum.inr (Sum.inl ⟨z,a⟩))

def runRank (t : Timeline) (c : Change) (g : Runs t c → Interval) (a : Extras t c) :=
  (beforeSet (localKey (fun z => priority (g z))) (runGroup t c a.1) (.inr (.inl a))).card

theorem excluded_run (a : Extras t c) :
    excluded b.rowNumber a = runRank t c (p.runPoint k t r c x) a := by
  let i : Runs t c → Visits t c (Observations G F h) N := fun z => .inr (.inl z)
  have inj : Function.Injective i := fun _ _ e => Sum.inl.inj (Sum.inr.inj e)
  have group : groupAt t c (Observations G F h) N a.1 = (runGroup t c a.1).image i := by
    rw [runGroup,image_union,image_image,image_image]
    rfl
  rw [excluded,group]
  exact local_before (fun v => priority (b.loc v)) rowTie i
    (fun z => priority (p.runPoint k t r c x z)) (fun _ => rfl) (fun _ => rfl)
    inj _ (.inr (.inl a))

end Reads
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Board

variable {X : Type} (loc : X → Interval)

def eligible (u z : X) := (loc z).continued = false ∧
  (leg (loc u) (loc z)).delta ≠ 0

def excess (u z : X) :=
  if (loc z).continued then 0 else
    (leg (loc u) (loc z)).delta / 2^((loc z).finish-(loc z).start)

theorem excess_nn (u z : X) : 0 ≤ excess loc u z := by
  unfold excess
  split
  · exact le_rfl
  exact div_nonneg (Donor.Leg.nonneg _) (by positivity)

end Board

namespace Reads
variable {G F H B N I : Type} {q h : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
  {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
  [Fintype G] [Fintype F] [Fintype H] [Fintype B] [Fintype N]
  [DecidableEq G] [DecidableEq F] [DecidableEq H] [DecidableEq B] [DecidableEq N] [Subsingleton N]
  (b : p.Reads k t r S c x I (Observations G F h) N)

open Board

theorem lift_raw {P Y : Type} [Fintype P] [DecidableEq P] [Fintype Y] [DecidableEq Y]
    (b : p.Reads k t r S c x I P N) (i : Visits t c P N ↪ Y)
    (loc : Y → Interval) (pay : Y → ℚ) (A M : Finset P) (g : P → Bool) (D : Finset Y)
    {n : ℕ} (e : Fin n ≃ Visits t c P N) (m : ℕ)
    (nn : ∀ z, 0 ≤ pay z)
    (eq : ∀ z, loc (i z) = b.loc z)
    (le : ∀ z, b.rateAt e m M g z ≤ pay (i z))
    (tail : ∀ z ∈ A, i (.inl z) ∈ D) :
    b.bill e m M A g ≤ Donor.direct (Board.eligible loc) pay (Board.excess loc) D (univ.image i) := by
  unfold bill
  refine Donor.direct_embed i b.allowed (Board.eligible loc) (A.image Sum.inl) D
    (b.rateAt e m M g) (b.donor A) pay (Board.excess loc) (b.rate_nn e m M g)
    (b.donor_nn A) nn (Board.excess_nn loc) ?_ ?_ le ?_
  · intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact tail z hz
  · intro u _ z edge
    rw [Board.eligible,eq,eq]
    exact edge
  · intro u hu z _
    rw [donor,if_pos hu,arc,Board.excess,eq,eq]

theorem lift_bill (a : G ↪ H) (f : F ↪ B)
    (loc : Board t c H B N h → Interval) (pay : Board t c H B N h → ℚ)
    {n : ℕ} (e : Fin n ≃ Board t c G F N h) (m : ℕ) (hide : G → Prop)
    (nn : ∀ z, 0 ≤ pay z)
    (eq : ∀ z, loc (lift a f z) = b.loc z)
    (le : ∀ z, b.rateAt e m (firstGroup G F h) isGuard z ≤ pay (lift a f z)) :
    b.bill e m (firstGroup G F h) (usable G F h hide) isGuard ≤
      Donor.cappedDirect (Board.eligible loc) pay (Board.excess loc) sinks (sources a f) := by
  rw [Donor.cappedDirect,if_pos (Board.separate a f),← image_lift]
  exact b.lift_raw (lift a f) loc pay _ _ _ _ e m nn eq le (Board.tail a f hide)

end Reads
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Board
variable {H B N : Type} {t : Timeline} {c : Change} {h : ℕ}
    (k : Fin 3) (q m : ℕ) [Fintype N] (date : N → ℕ)
    (loc : Board t c H B N h → Interval)
    (rank : H → ℕ) (run : Extras t c → ℕ)

def basic (v : Interval) (guard : Bool) (d : ℕ) : ℚ :=
  (Retained.Local.basicPrice (Event.width k) q v.start - (d : ℚ) +
    ((Retained.Local.exitPrice (Event.width k) m v.start guard : ℚ) +
      ∑ n, Reads.immediate v.start (date n) guard)) / Retained.Prefix.scale v

def deduction : Observations H B h → ℕ :=
  Sum.elim rank (fun _ => 0)

def base (a : Board t c H B N h) : ℚ :=
  if (loc a).continued then 1 / 2^((loc a).finish-(loc a).start)
  else max 0 (match a with
    | .inl z => basic k q m date (loc a) (isGuard z) (deduction rank z)
    | .inr (.inl (.inr (.inl u))) => basic k q m date (loc a) false (run u)
    | _ => 0)

theorem base_nn (a) : 0 ≤ base k q m date loc rank run a := by
  unfold base
  split
  · positivity
  exact le_max_left _ _

end Board

namespace Reads
open Board

variable {G F H B N I : Type} {q h : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
  {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
  [Fintype G] [Fintype F] [Fintype N]
  [DecidableEq G] [DecidableEq F] [DecidableEq N]
  (b : p.Reads k t r S c x I (Observations G F h) N)

theorem rate_lift (a : G ↪ H) (f : F ↪ B) (m : ℕ)
    (loc : Board t c H B N h → Interval) (rank : H → ℕ)
    (eq : ∀ z, loc (lift a f z) = b.loc z)
    (key : ∀ z, rank (a z) = firstRank (fun y => b.point (.inl y)) z)
    (z : Board t c G F N h) :
    b.rateAt b.rowNumber m (firstGroup G F h) isGuard z =
      Board.base k q m b.date loc rank (runRank t c (p.runPoint k t r c x)) (lift a f z) := by
  have ded (v : Observations G F h) :
      (reserved b.rowNumber (firstGroup G F h) v).card =
        deduction rank (Sum.map a (Sum.map f id) v) := by
    rcases v with g|v
    · exact (b.reserved_first _ (fun _ => rfl) g).trans (key g).symm
    · rw [reserved,if_neg (by simp [firstGroup])]
      rfl
  unfold rateAt Board.base
  simp only [eq]
  by_cases hc : (b.loc z).continued = true
  · simp only [hc,if_true]
  rw [if_neg hc,if_neg hc]
  rcases z with z|((u|v|w)|n)
  · simp only [priceAt,surcharge,ded]
    rcases z with z|z|z <;> rfl
  · rfl
  · simp only [b.excluded_run,priceAt,surcharge]
    rfl
  · rfl
  · rfl

end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
