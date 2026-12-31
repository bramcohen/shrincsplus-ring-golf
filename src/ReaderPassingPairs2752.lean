import ReaderPassingAbsorb2752
import VerifierPairsEnd2752

/-! Ordered calls at the nine absorbing columns in their three groups.
See ReaderPassingQueries2752. -/
namespace Alias29.U2752.Verifier.Absorb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open Uniform2753.CountScreen (Row)
open PairWrite (Ends Bank Prefix src dst)
open FoldRound (Node Address)
open PairSelector hiding row
open Pairs (selectorBase Selectors)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 9500
set_option maxHeartbeats 950000
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
variable {s u : MachineState} {l : Fin 4} {v : Draw.Entry l.val} {ys : Ends} {g : Tier}

def priorEnds (f : Fin 9 → Ends → Ends) (g : Tier) (ys : Ends) (m : Nat) :=
  (List.range m).foldl (fun zs j =>
    if hi : g.head.val+j < 9 then f ⟨g.head.val+j,hi⟩ zs else zs) ys

def tierCalls (f : Fin 9 → Ends → Ends) (q : Fin 9 → Ends → List Query)
    (g : Tier) (ys : Ends) : Nat → List Query
  | 0 => []
  | m+1 => tierCalls f q g ys m ++
      if hi : g.head.val+m < 9 then q ⟨g.head.val+m,hi⟩ (priorEnds f g ys m) else []

def groupCalls (f : Fin 9 → Ends → Ends) (q : Fin 9 → Ends → List Query) (ys : Ends) :=
  let b := priorEnds f .first ys 4
  let c := priorEnds f .middle b 2
  tierCalls f q .first ys 4 ++ (tierCalls f q .middle b 2 ++ tierCalls f q .last c 3)

attribute [local irreducible] image Riscv.execute appendEnd requests

theorem tier_prefix (d : Live s u l v g g.head.val ys) (h : Hash)
    (m : Nat) (cap : g.head.val+m ≤ g.stop) :
    ∃ z, Frame u z l g.head.val (g.head.val+m) ∧
      Live s z l v g (g.head.val+m) (ends h s l v g ys m) ∧
      PrefixCalls h image u z (tierCalls (appendEnd h s l v) (requests h s l v) g ys m) := by
  induction m with
  | zero => exact ⟨u,⟨.refl _ _,fun _ _ _ => rfl⟩,d,steps_calls h (Steps.refl u)⟩
  | succ m ih =>
    obtain ⟨t,f,a,go⟩ := ih (by omega)
    have ok : g.head.val+m < 9 := by have := g.bounds; omega
    let i : Fin 9 := ⟨g.head.val+m,ok⟩
    obtain ⟨z,fr,b,run⟩ := turn_calls (i := i) a (by unfold i; simp) (by unfold i; simp; omega) h
    have next : ends h s l v g ys (m+1) = appendEnd h s l v i (ends h s l v g ys m) := by
      rw [ends,List.range_succ,List.foldl_append,List.foldl_cons,dif_pos ok]
      rfl
    rw [next,tierCalls,dif_pos ok]
    exact ⟨z,f.trans fr (by omega) (by omega),b,go.trans run⟩

#print axioms tier_prefix

theorem tier_calls (d : Live s u l v g g.head.val ys) (h : Hash) :
    ∃ z, Frame u z l g.head.val g.stop ∧ Live s z l v g g.stop (ends h s l v g ys g.length) ∧
      PrefixCalls h image u z (tierCalls (appendEnd h s l v) (requests h s l v) g ys g.length) := by
  have done : g.head.val + g.length = g.stop := Nat.add_sub_of_le g.bounds.1.le
  have out := tier_prefix d h g.length done.le
  rw [done] at out
  exact out

#print axioms tier_calls

-- Compare the folds with symbolic length before specializing the three tiers.
private theorem ends_prior (h : Hash) (s : MachineState) (l : Fin 4) (v : Draw.Entry l.val)
    (g : Tier) (ys : Ends) (m : Nat) :
    ends h s l v g ys m = priorEnds (appendEnd h s l v) g ys m := by
  rfl

#print axioms ends_prior

attribute [local irreducible] ends tierCalls priorEnds

private theorem join_lists {h : Hash} {r t w p z : MachineState} {xs ys zs : List Query}
    (a : PrefixCalls h image u r xs) (b : PrefixCalls h image r t [])
    (c : PrefixCalls h image t w ys) (d : PrefixCalls h image w p [])
    (e : PrefixCalls h image p z zs) :
    PrefixCalls h image u z (xs ++ (ys ++ zs)) := by
  simpa only [List.nil_append] using a.trans (b.trans (c.trans (d.trans e)))

#print axioms join_lists

private theorem join_tiers {h : Hash} {z : MachineState}
    (f : Fin 9 → Ends → Ends) (q : Fin 9 → Ends → List Query)
    (b c : Ends) (i j k : Nat)
    (hb : b = priorEnds f .first ys i) (hc : c = priorEnds f .middle b j)
    (hi : i = 4) (hj : j = 2) (hk : k = 3)
    (run : PrefixCalls h image u z (tierCalls f q .first ys i ++
      (tierCalls f q .middle b j ++ tierCalls f q .last c k))) :
    PrefixCalls h image u z (groupCalls f q ys) := by
  subst c
  subst b
  subst i
  subst j
  subst k
  exact run

#print axioms join_tiers

theorem groups_calls (a : Live s u l v .first 0 ys) (h : Hash) :
    ∃ z, Live s z l v .last 9 (allEnds h s l v ys) ∧ Preserved u z l ∧
      PrefixCalls h image u z (groupCalls (appendEnd h s l v) (requests h s l v) ys) := by
  obtain ⟨r,f₁,b,t₁⟩ := tier_calls a h
  obtain ⟨q,e₁,c,m₁⟩ := extend .afterFour b
  obtain ⟨w,f₂,d,t₂⟩ := tier_calls (g := .middle) c h
  obtain ⟨p,e₂,e,m₂⟩ := extend .afterSix d
  obtain ⟨z,f₃,out,t₃⟩ := tier_calls (g := .last) e h
  refine ⟨z,?_,?_,?_⟩
  · simp only [show Tier.first.length = 4 by rfl,show Tier.middle.length = 2 by rfl,
      show Tier.last.length = 3 by rfl] at out
    unfold allEnds
    exact out
  · intro x w₀ w₁ w₂
    rw [f₃.preserves (by decide) x w₀ w₁ w₂,m₂ x w₂,
      f₂.preserves (by decide) x w₀ w₁ w₂,m₁ x w₂,f₁.preserves (by decide) x w₀ w₁ w₂]
  · let b₁ := ends h s l v .first ys Tier.first.length
    let b₂ := ends h s l v .middle b₁ Tier.middle.length
    exact join_tiers (ys := ys) (appendEnd h s l v) (requests h s l v) b₁ b₂
      Tier.first.length Tier.middle.length Tier.last.length
      (ends_prior h s l v .first ys _) (ends_prior h s l v .middle b₁ _)
      rfl rfl rfl (join_lists t₁ (steps_calls h e₁) t₂ (steps_calls h e₂) t₃)

#print axioms groups_calls
end Alias29.U2752.Verifier.Absorb
namespace Alias29.U2752.Verifier.PairsEnd
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.CountScreen hiding row
open Uniform2752.Digest (Accepted)
open Keygen.RootPackets (Pair)
open PairWrite (Ends)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 11000
set_option maxHeartbeats 1100000

open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open FirstPlain (remaining)

variable {k l : Fin 4} {s u t z : MachineState} {h : Hash} {a : Accepted}
  {w : Wire.Sig2752 k} {p : Pair} {v : Draw.Entry l.val}
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease

def pairCalls (h : Hash) (a : Accepted) (w : Wire.Sig2752 k) (l : Fin 4) (v : Draw.Entry l.val) :=
  Absorb.groupCalls (append h a w l v) (fun i ys =>
    Absorb.absorbCalls h l i ys
      ⟨l.val,(DrawEntry.tree a l).toNat,DrawEntry.leaf a l,Absorb.index l i.val⟩
      (Absorb.start l v i) (Absorb.digit l v i) (BitVec.ofNat 129 (tip w l i)))
    (FirstPlain.endpoints h a w l v)

attribute [local irreducible] Absorb.groupCalls image Riscv.execute

private theorem pair_append (e : DrawEntry.Entry s a l p) (r : Unpack.Records s w)
    (h : Hash) (v : Draw.Entry l.val) :
    Absorb.appendEnd h s l v = append h a w l v := by
  obtain ⟨tree,leaf,_⟩ := e.data.address l
  funext i ys
  simp only [Absorb.appendEnd,Absorb.result,Absorb.address,tree,leaf,Absorb.markNode,
    Plain.marks,read r,append]

#print axioms pair_append

private theorem pair_requests (e : DrawEntry.Entry s a l p) (r : Unpack.Records s w)
    (h : Hash) (v : Draw.Entry l.val) :
    Absorb.requests h s l v = fun i ys =>
      Absorb.absorbCalls h l i ys
        ⟨l.val,(DrawEntry.tree a l).toNat,DrawEntry.leaf a l,Absorb.index l i.val⟩
        (Absorb.start l v i) (Absorb.digit l v i) (BitVec.ofNat 129 (tip w l i)) := by
  obtain ⟨tree,leaf,_⟩ := e.data.address l
  funext i ys
  simp only [Absorb.requests,Absorb.address,tree,leaf,Absorb.markNode,Plain.marks,read r]

#print axioms pair_requests

private theorem pair_prefix {f g : Fin 9 → Ends → Ends} {q q' : Fin 9 → Ends → List Query}
    {ys : Ends} (first : PrefixCalls h image u t [])
    (tail : PrefixCalls h image t z (Absorb.groupCalls f q ys))
    (ef : f = g) (eq : q = q') :
    PrefixCalls h image u z (Absorb.groupCalls g q' ys) := by
  subst g
  subst q'
  simpa only [List.nil_append] using first.trans tail

#print axioms pair_prefix

theorem pair_calls (d : FirstPlain.Done s u h a w l p v) (e : DrawEntry.Entry s a l p)
    (r : Unpack.Records s w) (tab : Pairs.Selectors s) :
    ∃ z, Done s u z h a w l v ∧ PrefixCalls h image u z (pairCalls h a w l v) := by
  obtain ⟨t,o,dec,ready,bank⟩ := d.stages
  obtain ⟨b,first,pairs⟩ := Pairs.run ready bank
  have entry := Absorb.enter dec ready bank pairs e.draw.bound tab (fields r l)
  obtain ⟨z,live,mem,tail⟩ := Absorb.groups_calls entry h
  rw [ends e.data r] at live
  refine ⟨z,finish d r live (frame pairs mem),?_⟩
  unfold pairCalls
  exact pair_prefix (steps_calls h first) tail (pair_append e r h v) (pair_requests e r h v)

#print axioms pair_calls
end Alias29.U2752.Verifier.PairsEnd
