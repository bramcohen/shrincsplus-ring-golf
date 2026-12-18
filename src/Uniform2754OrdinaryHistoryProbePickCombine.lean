import Uniform2754OrdinaryHistoryProbePickScheme
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

variable {A B : Bundle H} {X Y : Finset Wide.Ticket} {S : Finset H} {K P : Scheme}

theorem respectsExpand {a : Chart} (h : respects a X) (sub : X ⊆ Y) : respects a Y :=
  fun i => (h i).trans sub

theorem PricesAt.congr (h : PricesAt A X S K) {f g : Chart → ℚ}
    (e : ∀ a,respects a X → f a=g a) : K f=K g :=
  le_antisymm (h.mono _ _ (fun d h => (e d h).le)) (h.mono _ _ (fun d h => (e d h).ge))

def chain (K P : Scheme) : Scheme :=
  fun f => K (fun a => P (fun b => f (prepend a b)))

theorem PricesAt.combine (a : PricesAt A X S K) (b : PricesAt B Y S P)
    (sep : Disjoint X Y) : PricesAt (join A B) (X ∪ Y) S (chain K P) := by
  constructor
  · intro f
    rw [jointEval,a.bill,chain]
    apply a.congr
    intro d hd
    change roleSum d.menu S (fun p => evaluate B (account p f)) =
      P (fun e => actual S f (prepend d e))
    calc
      _ = ∑ v ∈ available d.D S,∑ x ∈ Fintype.piFinset d.menu,
        P (fun e => actual (S \ univ.image v) (fun q => f (attach (writeAt v x) q)) e) := by
          apply sum_congr rfl
          intro v _
          apply sum_congr rfl
          intro x hx
          dsimp only
          rw [b.bill]
          exact b.congr (fun e he => remain hd he sep _ _ hx _ _)
      _ = _ := by
          have eq (e : Chart) : actual S f (prepend d e) =
              ∑ v ∈ available d.D S,∑ x ∈ Fintype.piFinset d.menu,
                actual (S \ univ.image v) (fun q => f (attach (writeAt v x) q)) e :=
            joinRoles d.menu e.menu S f
          simp_rw [eq]
          rw [b.linear]
          apply sum_congr rfl
          intro v _
          rw [b.linear]
  · intro Z s g
    unfold chain
    simp_rw [b.linear]
    rw [a.linear]
  intro f g h
  apply a.mono
  intro x hx
  apply b.mono
  intro y hy
  exact h _ (respectsPair (respectsExpand hx subset_union_left) (respectsExpand hy subset_union_right))

#print axioms PricesAt.combine
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
