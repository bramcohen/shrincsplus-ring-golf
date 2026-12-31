import Uniform2754OutsideTripleAheadShort
import Uniform2754OutsideTripleMandatoryPrice
import Uniform2754OutsideTripleOverlapTraffic
import Uniform2754OutsideTripleOwnerTraffic
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
open Finset Contacts Batch Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
variable {n t s c u : ℕ} {k : Fin 3} {r x y z : Ticket}

def LeftAt (k : Fin 3) (t : ℕ) (r : Ticket) (c : ℕ) (x : Ticket) :=
  ∃ b,b < 2^c ∧ At k t r (c,b) x

theorem leftDepth (hc : c<6) (hit : LeftAt k t r c x) : Units.depth k t r x = c := by
  obtain ⟨b,h,a⟩ := hit
  exact Units.depthEq ((mem_tokens _).mpr ⟨by change c<10;omega,h.le⟩) a

private theorem leftUnique (hc : c<6) (hi : u≤11) (eq : t+1+c=s+u)
    (endp : t+10 ≤ 44) (hx : LeftAt k t r c x) (hy : LeftAt k t r c y)
    (a : Bridge.fixed k s (u+(9-c)) x z) (b : Bridge.fixed k s (u+(9-c)) y z) :
    x=y := by
  have endEq : s+(u+(9-c))=t+10 := by omega
  have toOwn {w : Ticket} (h : Bridge.fixed k s (u+(9-c)) w z) :
      Owner.fixed k (t+10) w z := by
    rw [←endEq]
    exact ⟨h.1.2.1,fun i hi => h.1.2.2 i (Or.inr hi),h.2⟩
  have lx := leftDepth hc hx
  have ly := leftDepth hc hy
  have p := Owner.uniqueSite hc (toOwn a) (toOwn b) lx ly
  refine Owner.keyUnique hc (toOwn a) (toOwn b) lx ly (Prod.ext (a.1.1.trans b.1.1.symm) ?_)
  rw [eq] at p
  have e := congrArg Fin.val p
  have start := (Bridge.start a.1 (by omega)).trans (Bridge.start b.1 (by omega)).symm
  rw [position _ s u,position (Event.path k y) s u,start] at e
  have bits : read (Event.path k x) s u = read (Event.path k y) s u := by
    apply faithful
    have l := small u (read (Event.path k x) s u)
    have h := small u (read (Event.path k y) s u)
    have v := Nat.pow_le_pow_right (by decide : 0<2) hi
    omega
  change read (Event.path k x) 0 (t+1+c) = read (Event.path k y) 0 (t+1+c)
  funext i
  simp only [read,zero_add]
  by_cases low : i.val < s
  · let j : Fin 44 := ⟨i.val,by omega⟩
    exact (a.1.2.2 j (Or.inl low)).trans (b.1.2.2 j (Or.inl low)).symm
  have d := congrFun bits ⟨i.val-s,by omega⟩
  simpa only [read,show s+(i.val-s)=i.val by omega] using d

def priceAt (u c : ℕ) : ℚ := 1/((2:ℚ)^(u-2-c)-1)

private theorem arith (hc : c<6) (lo : 8≤u) (hi : u≤11) :
    0 < (2^(u+(9-c))/2049:ℕ) ∧
      1/((2^(u+(9-c))/2049:ℕ):ℚ) = priceAt u c := by
  interval_cases u <;> interval_cases c <;> norm_num [priceAt]

set_option linter.constructorNameAsVariable false in
theorem leftBridge (hc : c<6) (lo : 8≤u) (hi : u≤11) (eq : t+1+c=s+u) (endp : t+10 ≤ 44)
    (W : Ticket → ℚ) (nn : ∀ x,0≤W x)
    (ok : ∀ x y,Bridge.fixed k s (u+(9-c)) x y → W x = W y) :
    (∑ x, if LeftAt k t r c x then W x else 0) ≤ priceAt u c * ∑ x,W x := by
  obtain ⟨p,q⟩ := arith hc lo hi
  rw [←q]
  refine disjointCharge _ (Bridge.fixed k s (u+(9-c))) _ _ nn (by positivity) ?_ ?_
  · exact fun _ _ _ => leftUnique hc hi eq endp
  intro x _
  rw [←sum_filter]
  have h := sum_le_sum (s:=univ.filter (Bridge.fixed k s (u+(9-c)) x))
    (fun y hy => (ok x y (mem_filter.mp hy).2).le)
  rw [sum_const,nsmul_eq_mul] at h
  have l := Bridge.count (s:=s) (m:=u+(9-c)) k (by omega) x
  rw [one_div,le_inv_mul_iff₀ (Nat.cast_pos.mpr p)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) (nn x)).trans h

#print axioms leftBridge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
