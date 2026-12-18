import Uniform2754OutsideTriplePhysicalAlternate
import Uniform2754OutsideTriplePhysicalFirst
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

private theorem reached {f : FrameOf} {p : Path} {a t x y d : ℕ}
    (start : f.atSite a (p.site (t+a)) x) (stop : f.atSite d (p.site (t+d)) y)
    (le : a ≤ d) (hy : y < 2049) : price x (d-a) y ≠ 0 := by
  have e : a+(d-a)=d := by omega
  have v : t+a+(d-a)=t+d := by omega
  have b := landing (y:=y) (n:=d-a) start (by rw [e,v];exact stop) hy
  have z : (y+2049-(x*2^(d-a))%2049)%2049 =
      (index f p (t+a) (d-a)).val%2049 := by omega
  rw [price,z,if_pos (lt_of_le_of_lt (Nat.mod_le _ _) (index f p (t+a) (d-a)).isLt)]
  positivity

variable {j n d : ℕ} {k i : Fin 3} {r : Ticket} {a : Bucket n} {v : Names n}

/-- The two possible early exceptions for the full window. At an alternate site
only the far marker at age nine can occur. -/
theorem windowDelay (h : pins j k a r v) (lo : 2 ≤ d) (hi : d ≤ 9)
    {y : ℕ} (hw : window d y)
    (stop : (firstFrame k r j).atSite d ((Event.path k (a (v.2 i))).site (j+1+d)) y) :
    (i=0 ∧ d=9) ∨
    (i=2 ∧ bit j k r v.1 (fun i => a (v.2 i)) = true ∧ ¬alternate d y) := by
  have low : 2^d ≤ 512 := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 9)).trans (by decide)
  have hy : y < 2049 := by unfold window at hw;rw [pow_succ] at hw;omega
  let b := bit j k r v.1 (fun i => a (v.2 i))
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have ha := (shapes v.1).1
  have hc := (shapes v.1).2.1
  have le : level (far v.1) (near v.1) i ≤ d := by
    fin_cases i
    · exact show far v.1 ≤ d by omega
    · exact show 1 ≤ d by omega
    exact show near v.1+1 ≤ d by omega
  have g : price (startSite (near v.1) b.toNat i) (d-level (far v.1) (near v.1) i) y ≠ 0 :=
    reached (p:=Event.path k (a (v.2 i))) (t:=j+1) (namedStart h i) stop le hy
  fin_cases i
  · left
    refine ⟨rfl,?_⟩
    by_contra ne
    exact g (noFar ha lo (by omega) hw)
  · exact (g (noMiddle lo hi hw)).elim
  right
  refine ⟨rfl,?_,fun alt => g (noNearEither hc hb lo hi alt)⟩
  by_contra ne
  have z : b = false := Bool.eq_false_iff.mpr ne
  have q : price ((1024+2^near v.1)*2+b.toNat) (d-near v.1-1) y = 0 := by
    rw [z]
    exact noNear hc lo hi hw
  exact g q

theorem continuingEarly (h : pins j k a r v) (lo : 2 ≤ d) (hi : d ≤ 8)
    {y : ℕ} (hw : window d y)
    (stop : (firstFrame k r j).atSite d ((Event.path k (a (v.2 i))).site (j+1+d)) y) :
    i=2 ∧ bit j k r v.1 (fun i => a (v.2 i)) = true ∧ 2^d ≤ y ∧ y < 2^(d+1) := by
  obtain ⟨_,e⟩|⟨hi,hb,ha⟩ := windowDelay (i:=i) h lo (by omega) hw stop
  · omega
  exact ⟨hi,hb,hw.resolve_right ha⟩

theorem delay (h : pins j k a r v) (he : Eligible j k r (a (v.2 i)) d) :
    9 ≤ d ∧ (d = 9 → i = 0) := by
  by_cases late : 9 < d
  · exact ⟨late.le,by omega⟩
  obtain ⟨lo,_,demand⟩ := he
  obtain ⟨y,hw,stop⟩ := demandAlternate (anchor k r j) (by omega : 1 ≤ d) demand
  obtain ⟨e,z⟩|⟨_,_,no⟩ := windowDelay (i:=i) h lo (by omega) (Or.inr hw) stop
  · exact ⟨z.ge,fun _ => e⟩
  exact (no hw).elim

theorem firstDelay (h : pins j k a r v)
    (e : firstAge j k r (a (v.2 i)) = some d) : 9 ≤ d ∧ (d = 9 → i = 0) :=
  delay h (firstAge_some.mp e).1

theorem inwardNoAlias (h : pins j k a r v) (lo : 2 ≤ d) (hi : d ≤ 9) (lim : j+1+d ≤ 44) :
    ¬ Demand (Event.path k (a (v.2 2))) (Event.path k r) (j+1+d) := by
  intro use
  obtain ⟨le,e⟩ := delay (i:=2) h ⟨lo,lim,use⟩
  exact (by decide : (2:Fin 3) ≠ 0) (e (le_antisymm hi le))

#print axioms windowDelay
#print axioms continuingEarly
#print axioms delay
#print axioms firstDelay
#print axioms inwardNoAlias
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
