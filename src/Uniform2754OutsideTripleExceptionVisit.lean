import Uniform2754OutsideTripleExceptionPin
import Uniform2754OutsideTripleDepleteNear
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Function
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 18000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r x : Ticket}
    {W : Bucket n → ℚ} {e : Token}

def enters (k : Fin 3) (t : ℕ) (r x : Ticket) :=
  Pair ((Event.path k r).site (t+1)) ((Event.path k x).site (t+2))

private theorem arrival (visit : enters k t r x) :
    ∃ b : Bool, (firstFrame k r t).atSite 1 ((Event.path k x).site (t+2)) (2+b.toNat) := by
  let f := firstFrame k r t
  have a : f.atSite 0 ((Event.path k r).site (t+1)) 1 := by
    rw [(Event.path k r).follows t]
    unfold f firstFrame Sibling
    cases u : (Event.path k r).dir t <;>
      simp [FrameOf.atSite,orient,size,Geometry.same,_root_.Short2755.Primary.RootGame.Alias29.step]
  obtain ⟨b,h⟩ : ∃ b : Bool, (Event.path k x).site (t+2) =
      _root_.Short2755.Primary.RootGame.Alias29.step ((Event.path k r).site (t+1)) b := by
    rcases visit with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  refine ⟨f.turnBit b,?_⟩
  have inv : f.turnBit (f.turnBit b) = b := by
    cases u : f.reverse <;> simp [FrameOf.turnBit,u]
  rw [h]
  have z := f.stepSite a (f.turnBit b)
  rw [inv] at z
  exact z

/-- All visits to either child are harmless for the earlier dense probes,
even with arbitrary later trajectories. -/
theorem visitSilent (visit : enters k t r x) (tok : e ∈ tokens)
    (low : lower e < 512) : ¬ At k t r e x := by
  intro hit
  let f := firstFrame k r t
  let p := Event.tapes k (fun _ : Fin 1 => x)
  obtain ⟨b,hb⟩ := arrival visit
  obtain ⟨lo,hi⟩ := (mem_tokens e).mp tok
  rcases e with ⟨i,j⟩
  dsimp only at lo hi
  cases i with
  | zero =>
    have hj : j = 0 := by
      change (2*(j:ℤ)-1)*512 < 512 at low
      omega
    subst j
    have z : f.atSite 0 ((Event.path k x).site (t+1)) 1024 := by
      simpa only [Nat.cast_zero,add_zero] using hit.2.2
    let c := (Event.path k x).dir (t+1)
    have inv : f.turnBit (f.turnBit c) = c := by
      cases u : f.reverse <;> simp [FrameOf.turnBit,u]
    have next := f.stepSite z (f.turnBit c)
    rw [inv] at next
    rw [(Event.path k x).follows (t+1)] at hb
    have impossible : Geometry.same (2*1024+(f.turnBit c).toNat) (2+b.toNat) :=
      Eq.trans (Eq.symm next) hb
    cases q : f.turnBit c <;> cases b <;> simp [q,Geometry.same] at impossible
  | succ i =>
    have path := FrameOf.advanceSite (f:=f) (p:=p) (t:=t+1) (a:=0) (i:=1) hb i
    rw [Nat.add_comm 1 i] at path
    obtain ⟨w,l,u,d⟩ := path
    have eq : Geometry.same (size i*(2+b.toNat)+w) (1024+j) := Eq.trans d hit.2.2
    have cap := size_mono (show i ≤ 8 by omega)
    change size i ≤ 256 at cap
    have a : (j:ℤ) ≤ size (i+1) := by unfold size; exact_mod_cast hi
    rw [size_succ] at a
    cases b <;> simp only [Bool.toNat_true,Bool.toNat_false,Nat.cast_zero,Nat.cast_one,
      Geometry.same] at eq <;> omega

/-- Simultaneous prescribed visits and prescribed near aliases are free,
with no independence assumption on any of those tickets. -/
theorem denseMany (nn : ∀ a,0 ≤ W a) (free : Finset (Fin n))
    (fixed : ∀ j, j ∉ free → ∀ a,W a ≠ 0 →
      enters k t r (a j) ∨ ClassAt k t r true (a j))
    (rates : ∀ e ∈ tokens, lower e < 512 →
      ∃ p : Fin n → ℚ, (∀ j,0 ≤ p j) ∧ (∑ j ∈ free,p j) ≤ 30/2048 ∧
        ∀ j ∈ free,Local k t r W j e (p j))
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 1/64 * ∑ a,W a := by
  refine denseNear nn ?_ ht hn
  intro e he low
  obtain ⟨p,pos,cost,rate⟩ := rates e he low
  refine ⟨fun j => if j ∈ free then p j else 0,fun j => ite_nonneg (pos j) le_rfl,?_,?_⟩
  · rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    exact cost
  intro j
  dsimp only
  split
  · rename_i h
    exact rate j h
  rename_i h
  intro a
  rw [zero_mul]
  apply sum_nonpos
  intro x _
  split
  · rename_i yes
    have z : W (update a j x) = 0 := by
      by_contra nzero
      have paid := fixed j h _ nzero
      rw [update_self] at paid
      rcases paid with visit|nearby
      · exact visitSilent visit he low yes
      rw [nearToken nearby he yes] at low
      exact (by decide : ¬ lower (0,1) < 512) low
    exact z.le
  exact le_rfl

#print axioms denseMany
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
