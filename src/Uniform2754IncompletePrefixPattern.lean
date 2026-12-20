import Uniform2754IncompletePrefixAttach
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout

structure Plan where
  first : FrameOf
  start : ℤ
  split : ℕ
  pattern : Uniform2754.HighSource.Pattern

def plan (d : ↥(catalog j k L q)) : Plan :=
  ⟨d.val.first,d.val.start,d.val.left.length,Uniform2754.HighSource.code d.val.marks⟩

theorem frameEq {d e : ↥(catalog j k L q)} (eq : plan d = plan e) :
    d.val.frame = e.val.frame := by
  have f : d.val.first = e.val.first := congrArg Plan.first eq
  have s : d.val.start = e.val.start := congrArg Plan.start eq
  have a := (fitsSample d).site
  rw [f,s] at a
  have atEq := FrameOf.siteUnique a (fitsSample e).site
  have rev := (fitsSample d).reverse.trans ((congrArg FrameOf.reverse f).trans
    (fitsSample e).reverse.symm)
  exact (show ∀ x y : FrameOf, x.site = y.site → x.reverse = y.reverse → x = y by
    rintro ⟨x,r⟩ ⟨y,s⟩ he hr
    exact congrArg₂ FrameOf.mk he hr) _ _ atEq rev

theorem reconstruct {d e : ↥(catalog j k L q)} (eq : plan d = plan e)
    (labels : Uniform2754.HighSource.names d.val.marks = Uniform2754.HighSource.names e.val.marks) :
    d = e := by
  have pat := congrArg Plan.pattern eq
  have full := Uniform2754.HighSource.recover
    (congrArg Uniform2754.HighSource.Pattern.route pat)
    (congrArg Uniform2754.HighSource.Pattern.order pat) labels
  have len : d.val.left.length = e.val.left.length := congrArg Plan.split eq
  obtain ⟨l,r⟩ := List.append_inj (show d.val.left ++ d.val.right = e.val.left ++ e.val.right from full) len
  have f : d.val.first = e.val.first := congrArg Plan.first eq
  have s : d.val.start = e.val.start := congrArg Plan.start eq
  have w := frameEq eq
  apply Subtype.ext
  exact (show ∀ x y : Layout q, x.first = y.first → x.frame = y.frame → x.start = y.start →
      x.left = y.left → x.right = y.right → x = y by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩
    simp
    exact fun a b c u v => ⟨a,b,c,u,v⟩) _ _ f w s l r

#print axioms reconstruct
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
