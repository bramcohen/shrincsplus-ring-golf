import Alias29ContactsPairDiagonal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 11500

def bandRate (u b a n t : ℕ) : List (Bool → ℕ) :=
  let f := fun h d => rateUnit u b d a h
  let m := min t n
  let o := if t=2 then 1 else 0
  List.replicate (n-m) (f 1) ++ List.replicate (m-o) (f 2) ++ List.replicate o (f 4)
def supplyBands (w : Window) (u b q : ℕ) :=
  bandRate u b 2 w.y w.ty ++ bandRate u b 3 w.z w.tz ++
    List.replicate (q-w.k-w.x-w.y-w.z) (spareUnit w u b)

theorem supplyLength (w : Window) (u b q : ℕ) (v : validState w q) :
    (supplyBands w u b q).length = q-w.k-w.x := by
  have a := v.2.1
  have b := v.2.2.1
  have c := v.2.2.2
  unfold within at a b
  simp only [supplyBands,bandRate,List.length_append,List.length_replicate]
  split_ifs <;> omega

theorem pointList (L : List (Bool → ℕ)) (E T : ℕ) :
    countPoint L.get E T = (L.map (fun r => 1+r false*E+r true*T)).prod := by
  have a : (List.ofFn L.get).map (fun r => 1+r false*E+r true*T) =
      L.map (fun r => 1+r false*E+r true*T) := by rw [List.ofFn_get]
  rw [←a,List.map_ofFn,List.prod_ofFn]
  rfl

theorem supplyPoint (w : Window) (u b q E T : ℕ) :
    countPoint (supplyBands w u b q).get E T = integerBlock w u b q E T := by
  rw [pointList]
  simp only [supplyBands,bandRate,List.map_append,List.prod_append,List.map_replicate,
    List.prod_replicate,integerBlock,blockProduct,palette,one_pow,one_mul]
  ac_rfl

theorem supplyCode (w : Window) (u b q R : ℕ) :
    code (supplyBands w u b q).get q R = integerBlock w u b q R (R^(q+1)) :=
  supplyPoint w u b q R (R^(q+1))

theorem supplyDiag (w : Window) (u b q R : ℕ) (v : validState w q) (z : capBase w u b q ≤ R)
    {d : ℕ} (h : d≤q) :
    (∑ e ∈ range (d+1), unpack (capBase w u b q) (capCode w u b q) (slotIndex q d e)) =
      unpack R (integerBlock w u b q R R) d := by
  rw [capCode,←supplyCode,←supplyPoint]
  refine diagonal _ ?_ ?_ ?_ h
  · rw [Fintype.card_fin,supplyLength w u b q v];omega
  · rw [supplyPoint,capBase];omega
  rw [supplyPoint];unfold capBase at z;omega

theorem supplyLow (w : Window) (u b q R : ℕ) (v : validState w q) (z : capBase w u b q ≤ R)
    {d e D : ℕ} (h : d≤q) (a : e≤d) (t : d<D) :
    unpack (capBase w u b q) (capCode w u b q) (slotIndex q d e) =
      unpack R (integerBlock w u b q (R^(D+1)) (R^D)) (D*d+e) := by
  rw [capCode,←supplyCode,←supplyPoint]
  refine lowPoint _ ?_ ?_ ?_ h a t
  · rw [Fintype.card_fin,supplyLength w u b q v];omega
  · rw [supplyPoint,capBase];omega
  rw [supplyPoint];unfold capBase at z;omega
#print axioms supplyLow
#print axioms supplyDiag
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
