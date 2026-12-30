import Uniform2752LargeFirstShufflePool
import Uniform2752LargeFirstPrefixCount

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Rank

theorem same_card {X : Type} [Fintype X] (P Q : X → Prop)
    (a : DecidablePred P) (b : DecidablePred Q) (eq : ∀ x, P x ↔ Q x) :
    (@Finset.filter X P a univ).card = (@Finset.filter X Q b univ).card := by
  apply congrArg Finset.card
  ext x
  rw [@Finset.mem_filter X P a _ _,@Finset.mem_filter X Q b _ _,eq x]

theorem pi_count {B : Type} [Fintype B] [DecidableEq B] {X : B → Type}
    [∀ b, Fintype (X b)] (P : (b : B) → X b → Prop) :
    (univ.filter fun w : (b : B) → X b => ∀ b, P b (w b)).card =
      ∏ b, (univ.filter (P b)).card := by
  let f : (b : B) → X b → ℕ := fun b x => if P b x then 1 else 0
  have cnt (b : B) : (univ.filter (P b)).card = ∑ x, f b x := by
    simp only [f,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  simp_rw [cnt]
  rw [Fintype.prod_sum f]
  have ind (w : (b : B) → X b) :
      (∏ b, f b (w b)) = if ∀ b, P b (w b) then 1 else 0 := by
    split
    · next h => simp [f,h]
    · next h =>
        obtain ⟨b,hb⟩ := not_forall.mp h
        exact prod_eq_zero (mem_univ b) (by simp [f,hb])
  simp only [ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

theorem pair_count {X Y : Type} [Fintype X] [Fintype Y] (P : X → Y → Prop) :
    (univ.filter fun w : X × Y => P w.1 w.2).card =
      ∑ x, (univ.filter (P x)).card := by
  have cnt {B : Type} [Fintype B] (Q : B → Prop) :
      (univ.filter Q).card = ∑ b, if Q b then 1 else 0 := by
    rw [← sum_filter]
    simp
  simp only [cnt,Fintype.sum_prod_type]

end Rank
namespace Rank

theorem pair_product {X Y : Type} [Fintype X] [Fintype Y] (P : X → Prop) (Q : Y → Prop) :
    (univ.filter fun w : X × Y => P w.1 ∧ Q w.2).card =
      (univ.filter P).card * (univ.filter Q).card := by
  rw [← card_product]
  apply congrArg Finset.card
  ext w
  simp only [mem_filter,mem_product,mem_univ,true_and]

def dirMatches {n : ℕ} (r : Fin 5) (x : Draw n) (w : Fin 4 → Bool) :=
  if suffix r x.2 w then 2^(4-r.val) else 0

theorem additional_count {n m : ℕ} {S : Miss} (x : Fin m → ↥S × Draw n)
    (w : Fin m → Fin 4 → Bool) :
    (univ.filter fun a : Fin m → Fin 4 → Bool =>
      ∀ i, (padDraw (x i).1.val.succ (a i) (x i).2).2 = w i).card =
      ∏ i, dirMatches (x i).1.val.succ (x i).2 (w i) := by
  refine Eq.trans ?_ ((pi_count (fun (i : Fin m) (u : Fin 4 → Bool) =>
    (padDraw (x i).1.val.succ u (x i).2).2 = w i)).trans ?_)
  · exact Rank.same_card _ _ _ _ (fun _ => Iff.rfl)
  refine prod_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (prefix_count (x i).1.val.succ (x i).2 (w i))
  exact Rank.same_card _ _ _ _ (fun _ => Iff.rfl)

end Rank
namespace Tariff
open Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)

abbrev LocalOrder (t : Timeline) (c : Change) (z : Fin 11) :=
  Equiv.Perm (Fin ((t.arrivals z).val - must (compulsory c z)))

abbrev LocalPad (t : Timeline) (c : Change) (z : Fin 11) :=
  (Fin ((t.arrivals z).val - must (compulsory c z)) → Fin 4 → Bool) × (Fin 4 → Bool)

def blockMatch {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (z : Fin 11) (e : LocalOrder t c z) (a : LocalPad t c z) : Prop :=
  let y := (x z).2
  tracks k r v z (labels z) (L := (p.rates k).law z) (a := compulsory c z)
    (i := t.state z.castSucc) (m := t.arrivals z)
    ((x z).1,Rank.padSamples (f := compulsory c z) a.1 a.2 (y.1,y.2.1 ∘ e,y.2.2))

theorem match_product {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) :
    p.matchCount k t r v c labels x =
      ∏ z, ∑ e, (univ.filter (p.blockMatch k t r v c labels x z e)).card := by
  let P := p.blockMatch k t r v c labels x
  refine Eq.trans ?_ ((Rank.pair_count (fun (e : Orders t c) (a : Pads t c) =>
    ∀ z, P z (e z) (a z))).trans ?_)
  · unfold matchCount
    exact Rank.same_card _ _ _ _ (fun _ => Iff.rfl)
  rw [Fintype.prod_sum (fun z e => (univ.filter (P z e)).card)]
  refine sum_congr rfl fun e _ => ?_
  refine Eq.trans ?_ (Rank.pi_count (fun z => P z (e z)))
  exact Rank.same_card _ _ _ _ (fun _ => Iff.rfl)

end Tariff
#print axioms Rank.additional_count
#print axioms Tariff.match_product
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
