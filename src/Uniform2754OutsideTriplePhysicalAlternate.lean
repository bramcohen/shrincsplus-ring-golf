import Uniform2754OrdinaryHistoryBoxes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def alternate (d y : ℕ) := 1024+2^d ≤ y ∧ y ≤ 1024+2^(d+1)

variable {w a : Path} {f : FrameOf} {t d c y b : ℕ}
theorem demandAlternate (h : f.atSite 0 (w.site t) 1)
    (hd : 1 ≤ d) (u : Demand a w (t+d)) :
    ∃ y : ℕ, alternate d y ∧ f.atSite d (a.site (t+d)) y := by
  rcases u with u|⟨l,o,p,q⟩
  · have k : AliasSite (a.site (t+d)) (w.site (t+d)) := usedAlias _ _ u
    obtain ⟨x,m,n,e⟩ := cone h d
    have g : f.atSite d (a.site (t+d)) (↑(x+1024:ℕ)) ∨
        f.atSite d (a.site (t+d)) (↑(x+1025:ℕ)) := by
      cases z : f.reverse <;> simp [AliasSite,FrameOf.atSite,Geometry.same,orient,z] at k e ⊢ <;> omega
    rcases g with g|g
    · exact ⟨x+1024,by unfold alternate;omega,g⟩
    exact ⟨x+1025,by unfold alternate;omega,g⟩
  obtain _|d := d
  · omega
  rw [q,show l=t+d by omega,←Nat.add_assoc]
  obtain ⟨x,m,n,e⟩ := cone h d
  have v := f.stepSite e (f.turnBit (w.dir (t+d)))
  rw [unturn,←Path.follows] at v
  let bit := (f.turnBit (w.dir (t+d))).toNat
  let y := 2*x+1024+(if o then 2-2*bit else 1)
  refine ⟨y,?_,?_⟩
  · have : bit ≤ 1 := by unfold bit;cases f.turnBit (w.dir (t+d)) <;> decide
    unfold alternate y
    rw [pow_succ] at n
    rw [pow_succ _ (d+1),pow_succ _ d]
    split <;> omega
  unfold y bit
  cases z : f.reverse <;> cases j : w.dir (t+d) <;> cases o <;>
    simp [FrameOf.atSite,Geometry.same,orient,z,FrameOf.turnBit,j,pairSite] at v ⊢ <;> omega

theorem noNearEither (hc : c ≤ 1) (hb : b ≤ 1) (lo : 2 ≤ d) (hi : d ≤ 9)
    (hw : alternate d y) : price ((1024+2^c)*2+b) (d-c-1) y = 0 := by
  rcases show b=0 ∨ b=1 by omega with rfl|rfl
  · exact noNear hc lo hi (Or.inr hw)
  unfold alternate at hw
  unfold price
  apply if_neg
  rcases show c=0 ∨ c=1 by omega with rfl|rfl <;> interval_cases d <;> norm_num at hw ⊢ <;> omega

/-- First alternate head. No restriction on the near bit. -/
structure Head (k : Fin 3) (r : Ticket) (j : ℕ) where
  path : Path
  d : ℕ
  age : ℕ
  low : 2 ≤ d
  early : d ≤ 9 → Demand path (Event.path k r) (j+1+d)
  ready : age ≤ d
  limit : j+1+d ≤ 44

variable {j : ℕ} {k : Fin 3} {r : Ticket}

theorem Head.lands (x : Head k r j) :
    ∃ y : ℕ, y < 2049 ∧ (x.d ≤ 9 → alternate x.d y) ∧
      (firstFrame k r j).atSite x.d (x.path.site (j+1+x.d)) y := by
  by_cases h : x.d ≤ 9
  · obtain ⟨y,m,u⟩ := demandAlternate (anchor k r j) (le_trans (by decide) x.low) (x.early h)
    have low : 2^x.d ≤ 512 := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (by decide)
    have lim : y < 2049 := by unfold alternate at m;rw [pow_succ] at m;omega
    exact ⟨y,lim,fun _ => m,u⟩
  obtain ⟨y,m,u⟩ := residue (firstFrame k r j) x.d (x.path.site (j+1+x.d))
  exact ⟨y,m,fun e => (h e).elim,u⟩

theorem Head.quote (x : Head k r j) (s : Fin 3) (bit : Bool)
    (hy : y < 2049) (hw : x.d ≤ 9 → alternate x.d y) :
    quoted (far s) (near s) x.age (endpoint (far s) (near s) x.d bit.toNat y) := by
  have hb : bit.toNat ≤ 1 := by cases bit <;> decide
  by_cases h : x.d ≤ 9
  · obtain ⟨z,hz,u⟩ := quotedPoint (shapes s) x.ready
      (show legal x.d 0 y from ⟨x.low,by decide,hy,fun _ => ⟨rfl,Or.inr (hw h)⟩⟩)
    refine ⟨z,hz,?_⟩
    intro i
    fin_cases i
    · exact u 0
    · exact u 1
    refine ⟨by simp [endpoint,hit];positivity,?_⟩
    apply (pointFee ((1024+2^near s)*2+bit.toNat) (x.d-near s-1) y).trans
    rw [noNearEither (shapes s).2.1 hb x.low h (hw h),Nat.cast_zero,zero_div]
    exact (u 2).1.trans (u 2).2
  exact quotedPoint (shapes s) x.ready ⟨x.low,hb,hy,fun e => (h e).elim⟩

#print axioms demandAlternate
#print axioms Head.quote
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
