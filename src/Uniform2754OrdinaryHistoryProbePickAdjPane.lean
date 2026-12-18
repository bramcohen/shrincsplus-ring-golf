import Uniform2754OrdinaryHistoryProbePickAdjRange
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Assignment Signed
variable {D G N W : Type} [Fintype D] [Fintype G] [Fintype N] [Fintype W]
    [DecidableEq D] [DecidableEq G] [DecidableEq N] [DecidableEq W]

def pane (d e s R r : ℕ) (cs : List Assignment.Block) (A Y : Vectors)
    (X : ℕ → Vectors) (c : ℕ) :=
  ∑ h ∈ range (d+1),coeff A h * entry d (e-s) s R r cs Y X (rateTable c) h

theorem adjPane (c : ℕ) (a : Full D G N W → Vectors)
    (g : D → ℚ × ℚ) (L : List D) (h : L.Nodup) (all : L.toFinset=univ)
    {m : N → ℚ} {z : N → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (B : Finset G) (r : ℕ) (Y : Vectors) (X : ℕ → Vectors)
    (proof : ∀ x ∈ Assignment.rows (univ : Finset D) (↥(Bᶜ)) (↥B) N W r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers (a (Assignment.pack B x)) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ (Y ++ X (∑ j ∈ support x,z j))) ∧
      (K.map Prod.fst).prod = (∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L) :
    (∑ x ∈ Assignment.rows (univ : Finset D) (↥(Bᶜ)) (↥B) N W r,
      mix (a (Assignment.pack B x)) (rateTable c) 0) ≤
      pane (Fintype.card D) (Fintype.card G) B.card (Fintype.card W) r cs (L.map g) Y X c := by
  have e : (L.map g).length = Fintype.card D := by
    rw [List.length_map,←List.toFinset_card_of_nodup h,all,card_univ]
  have t := adjEntry (L.map g) Y X (Fintype.card G-B.card) B.card (Fintype.card W)
    r cs (rateTable c)
  rw [e] at t
  unfold pane
  rw [←t]
  have k := pooledNet c (fun x => a (Assignment.pack B x)) g L h all r part
    (fun k => Y ++ X k) proof
  simpa only [Fintype.card_coe,card_compl] using k

#print axioms adjPane
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
