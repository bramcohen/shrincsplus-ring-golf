import Uniform2752LargeSweepBand

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

open _root_.Short2755.Primary.RootGame.Alias29.Contacts

def siteA (p : Path) (t : ℕ) := ((p.site t).val + 1024 + (p.dir t).toNat) % 2049
def siteD (p : Path) (t : ℕ) := ((p.site t).val + 1024 + (!p.dir t).toNat) % 2049
def siteO (p : Path) (t : ℕ) := (2*(p.site t).val + 1024 + 2*(!p.dir t).toNat) % 2049

theorem placed_A (p : Path) (t : ℕ) : placed p t 0 (siteA p t) := by
  exact ⟨(p.dir t).toNat,by cases p.dir t <;> decide,by simp [siteA]⟩

theorem placed_D (p : Path) (t : ℕ) : placed p t 0 (siteD p t) := by
  exact ⟨(!p.dir t).toNat,by cases p.dir t <;> decide,by simp [siteD]⟩

theorem placed_O (p : Path) (t : ℕ) : placed p t 1 (siteO p t) := by
  exact ⟨2*(!p.dir t).toNat,by cases p.dir t <;> decide,by simp [siteO,mul_comm 2]⟩

theorem siteO_shift (p : Path) (t : ℕ) :
    (siteO p t + 1) % 2049 =
      ((p.site (t+1)).val + 1024 + 3*(!p.dir t).toNat) % 2049 := by
  rw [siteO,p.follows]
  change _ = ((2*(p.site t).val + (p.dir t).toNat) % 2049 + 1024 +
    3*(!p.dir t).toNat) % 2049
  rw [Nat.mod_add_mod,add_assoc _ 1024 (3*_),Nat.mod_add_mod]
  cases p.dir t <;> simp <;> omega
/-- Residue distance at least 512 in either direction from the target. -/
def distant (p : Path) (s dst : ℕ) :=
  ∃ z, 512 ≤ z ∧ z ≤ 1537 ∧ dst % 2049 = ((p.site s).val+z) % 2049

theorem distant_shift (p : Path) (s dst t : ℕ) (far : distant p s dst) (le : t ≤ s) :
    ∃ z, 512 ≤ z ∧ z ≤ 1537 ∧ dst % 2049 =
      ((p.site t).val*2^(s-t)+bitWord p t (s-t)+z) % 2049 := by
  obtain ⟨z,l,h,eq⟩ := far
  refine ⟨z,l,h,?_⟩
  have k := position p t (s-t)
  rw [Nat.add_sub_of_le le] at k
  rw [eq,k,Nat.mod_add_mod]
  rfl

theorem guard_band (p : Path) (t dst : ℕ) (far : distant p (t+9) dst) :
    ∃ z, 512 ≤ z ∧ z ≤ 2048 ∧ dst % 2049 = ((p.site t).val*512+z) % 2049 := by
  obtain ⟨z,l,h,eq⟩ := distant_shift p (t+9) dst t far (by omega)
  rw [show t+9-t=9 by omega] at eq
  have hi : bitWord p t 9 < 512 := small 9 _
  exact ⟨bitWord p t 9 + z,by omega,by omega,by rw [eq,add_assoc];rfl⟩

def legD (p : Path) (t s dst : ℕ) : Leg := ⟨t,s,siteD p t,dst⟩
def legO (p : Path) (t s dst : ℕ) : Leg := ⟨t+1,s,siteO p t,dst⟩

theorem guard_D_min (p : Path) (t s dst : ℕ) (far : distant p s dst)
    (ne : (legD p t s dst).delta ≠ 0) : 9 ≤ s-t := by
  obtain ⟨live,_,hit⟩ := (legD p t s dst).support ne
  simp only [legD] at live hit
  obtain ⟨z,lo,hi,eq⟩ := distant_shift p s dst t far live.le
  have bits : bitWord p t (s-t) < 2^(s-t) := small _ _
  obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero (show s-t ≠ 0 by omega)
  rw [e] at eq bits hit
  by_contra bad
  exact guard_D (x := (!p.dir t).toNat) (by simp [siteD]) (by cases p.dir t <;> decide)
    eq lo hi bits (by omega) hit

theorem guard_O_min (p : Path) (t s dst : ℕ) (far : distant p s dst)
    (ne : (legO p t s dst).delta ≠ 0) : 8 ≤ s-(t+1) := by
  obtain ⟨live,_,hit⟩ := (legO p t s dst).support ne
  simp only [legO] at live hit
  obtain ⟨z,lo,hi,eq⟩ := distant_shift p s dst (t+1) far live.le
  have bits : bitWord p (t+1) (s-(t+1)) < 2^(s-(t+1)) := small _ _
  obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero (show s-(t+1) ≠ 0 by omega)
  rw [e] at eq bits hit
  by_contra bad
  exact guard_O (siteO_shift p t) (by cases p.dir t <;> decide) eq lo hi bits (by omega) hit

theorem guard_placed_min (p : Path) (a h : ℕ) (d : Leg)
    (src : placed p a h d.src) (finish : d.finish = a+h)
    (far : distant p d.start d.dst) (ne : d.delta ≠ 0) :
    9 ≤ d.start-a := by
  obtain ⟨live,_,hit⟩ := d.support ne
  obtain ⟨z,lo,hi,eq⟩ := distant_shift p d.start d.dst a far (by omega)
  obtain ⟨x,hx,hsrc⟩ := src
  have bits : bitWord p a (d.start-a) < 2^(d.start-a) := small _ _
  obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero (show d.start-d.finish ≠ 0 by omega)
  rw [e] at hit
  have hpow : (p.site a).val * 2^(d.start-a) =
      (p.site a).val * 2^h * 2^(m+1) := by
    rw [mul_assoc,← pow_add,show h+(m+1)=d.start-a by omega]
  rw [hpow] at eq
  by_contra bad
  have hx' : x ≤ 2^(d.start-a-(m+1)) := by
    rw [show d.start-a-(m+1)=h by omega]
    exact hx
  exact guard_X hsrc hx' eq lo hi bits (by omega) (by omega) hit

def normalTarget (p : Path) (s dst : ℕ) :=
  ∃ a g, placed p a g dst ∧ a+g = s ∧ g ≤ 9

theorem normal_min (p : Path) (a h : ℕ) (d : Leg)
    (src : placed p a h d.src) (finish : d.finish = a+h)
    (dest : normalTarget p d.start d.dst) (ne : d.delta ≠ 0) :
    10 ≤ d.start-a := by
  obtain ⟨b,g,placed',time,span⟩ := dest
  have h := (earlier_of_placed p a h b g d src placed' finish time.symm span ne).2
  omega

#print axioms guard_placed_min
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
