import Uniform2754OrdinaryHistoryProbePoolBlock
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance pricesProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {α : Type} (w : List Bool → Path) (t A : ℕ)
    (Z : List Bool → Rim.Span → Family α) (T : RimArithmetic.Rates)

theorem blockPrices (lo : 36≤t) (hi : t+4≤44)
    (cover : ∀ ys ∈ Seam.Tree.words 4,bits (w ys) t 4=ys)
    (next : ∀ ys, Prices T (Z ys)) :
    Prices (RimArithmetic.rationalBlock (heights t 4) A T)
      (fun U => blockFamily w t U Z A) := by
  intro U c h small
  rw [RimArithmetic.rationalBlock,pooledPhysical t 4 lo hi U w cover,unroll]
  apply sum_congr rfl
  intro ys _
  apply sum_congr rfl
  intro D _
  let s : SlotDraw := ⟨ys,D⟩
  let B := child w t U Z s
  let m := message w t U s
  let p := shape w t U s
  have law (i j : ℕ) (z : i+j≤c+h) :
      T (cut m.last) i j = ∑ a ∈ B.domain,B.weight a*(B.center a^i*B.active a^j) :=
    next ys m.last i j (z.trans small)
  change (-1:ℚ)^D.card * RimArithmetic.rationalRow A T p (cut m.last) m.count c h = _
  rw [rowMixture B.domain B.weight B.center B.active T A p (cut m.last) m.count c h law,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [←uniformLast]
  simp only [sum_div,mul_sum]
  apply sum_congr rfl
  intro i _
  change (-1:ℚ)^D.card * (B.weight a *
    (affine p (digitsLast i.val) (B.center a)^c *
      (((A:ℚ)-m.count)/256+B.active a+primary p (digitsLast i.val) (B.center a)/256)^h / 2025 /16)) =
      (-1:ℚ)^D.card * B.weight a / 32400 *
    (affine p (digitsLast i.val) (B.center a)^c *
      (((A:ℚ)-m.count)/256+B.active a+primary p (digitsLast i.val) (B.center a)/256)^h)
  ring

#print axioms blockPrices
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
