import Uniform2754OutsideTripleInteriorBundle
import Uniform2754OutsideTripleInteriorRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Schedule
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
variable {n j c l : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ} {E : Finset Token}
variable (S : Schedule n)

def Cluster (j c l : ℕ) (E : Finset Token) :=
  ∀ e ∈ E, e ∈ tokens ∧ e.1=c ∧ l ≤ e.2 ∧ e.2 < l + 2^(11-duration j c)

def anyAt (k : Fin 3) (j : ℕ) (r : Ticket) (E : Finset Token) (x : Ticket) :=
  ∃ e ∈ E, At k j r e x

theorem within {x : Ticket} (good : Cluster j c l E) (p : anyAt k j r E x) :
    block k j r c (11-duration j c) l x := by
  obtain ⟨⟨u,y⟩,mem,hit⟩ := p
  obtain ⟨_,eq,lo,hi⟩ := good _ mem
  change u=c at eq
  subst u
  exact ⟨y,by exact_mod_cast lo,by unfold Geometry.size; exact_mod_cast hi,hit⟩

private theorem ratio {u v : ℕ} (lo : 9 ≤ u) (hi : u ≤ 11) (lv : 7 ≤ v) (hv : v ≤ 11) :
    (↑(ceiling (2^u) * ceiling (2^v)) : ℚ) / ↑(2^(u+v)/2049 : ℕ) = unit u v := by
  interval_cases u <;> interval_cases v <;> norm_num [ceiling,unit]

theorem clusterLocal (supported : S.Supported k r W) (pre : ∀ i, ∀ s∈S.times i,s < j)
    (hj : j ≤ 27) (good : Cluster j c l E) (i : Fin n) (a : Bucket n) :
    (∑ x, if anyAt k j r E x then W (update a i x) else 0) ≤
      unit (S.span (j+c) i) (duration j c) * ∑ x,W (update a i x) := by
  let u := S.span (j+c) i
  let v := duration j c
  obtain ⟨lo,hi⟩ : 9 ≤ u ∧ u ≤ 11 := S.interval _ _
  have lv : 7 ≤ v := by unfold v duration;omega
  have hv : v ≤ 11 := by unfold v duration;omega
  have nn (x) := supported.nn (update a i x)
  by_cases can : ∃ d, W d ≠ 0 ∧ anyAt k j r E (d i)
  · obtain ⟨d,wd,e,mem,hit⟩ := can
    obtain ⟨tok,ec,low,high⟩ := good e mem
    by_cases early : duration j c=11
    · have only (y) (hy : y ∈ E) : y=e := by
        obtain ⟨_,eq,lo',hi'⟩ := good y hy
        rw [early] at high hi'
        exact Prod.ext (eq.trans ec.symm) (by omega)
      have iff (x) : anyAt k j r E x ↔ At k j r e x := by
        refine ⟨?_,fun p => ⟨_,mem,p⟩⟩
        rintro ⟨y,hy,p⟩
        rwa [only y hy] at p
      simpa only [iff,ec] using S.deepLocal supported pre hj tok i a
    have hc : c<10 := ec ▸ ((mem_tokens _).mp tok).1
    have endp : j+1+c+v ≤ 44 := by unfold v duration;omega
    have live := S.room tok hit (supported.seen d wd i) (pre i)
    rw [ec] at live
    let s := j+1+c-u
    have eq : j+1+c=s+u := by unfold duration at early;unfold s;omega
    rw [←ratio lo hi lv hv]
    refine Bridge.intervalPrice (s:=s) (k:=k) (by omega) (by omega) _ ?_ _ nn ?_
    · intro x y z hx hy fx fy
      have a : 11-duration j c ≤ 11 := by omega
      have back : 11-(11-duration j c)=v := by unfold v at *;omega
      refine Bridge.blockMid (z:=z) eq a ?_ ?_ (within good hx) (within good hy)
      · rwa [back]
      rwa [back]
    intro x y fix
    apply supported.stable a i x y fix.1.2.1 (Bridge.later fix 44 (by omega) le_rfl)
    intro z hz
    have room' : z+u ≤ j+c := live z hz
    exact Bridge.bridgeVisit fix (by omega) z (S.limit i z hz) (by omega)
  have p : 0 ≤ unit u v := by rw [←ratio lo hi lv hv];positivity
  refine le_trans (b:=0) (sum_nonpos ?_) (mul_nonneg p (sum_nonneg fun x _ => nn x))
  intro x _
  split
  · rename_i hx
    exact (Classical.byContradiction fun nz =>
      can ⟨update a i x,nz,by simpa only [update_self] using hx⟩ : W (update a i x) = 0).le
  exact le_rfl

#print axioms clusterLocal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Schedule
