import Uniform2754CarrierFourthOne
import Uniform2754CarrierPhysicalRow

/-! Combine all paid physical paths before applying the checked
rational day-20 cap. Group endpoints are parameters. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
open _root_.Uniform2754.CarrierDerivative.FourthMenu
noncomputable section
set_option maxHeartbeats 2000000

def ranked (r : FourthMenu) : Ranked := ⟨r.menu,r.weights,fun _ => []⟩

def valid (n k u a b : ℕ) (r : FourthMenu) :=
  shaped n k (r.a+r.menu.input.e) (ranked r) &&
    decide (r.a+r.menu.input.e+r.demand=k+u ∧ a ≤ r.demand ∧ r.demand ≤ b)

def menu (T : Table) (k u a b : ℕ) (lo hi : ℕ → ℕ) (y : ℕ) (r : FourthMenu) :=
  ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map (path T r k u a b (lo r.group) (hi r.group) y)).sum

theorem menu_le (T : Table) (n k u a b : ℕ) (lo hi : ℕ → ℕ) (y : ℕ) (r : FourthMenu)
    (ok : valid n k u a b r = true) (pay : Paid T r (k+u) (lo r.group) (hi r.group)) :
    menu T k u a b lo hi y r * 2^144 ≤ totalCharge (min u b) y (menuCost (k+u) r) := by
  rw [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨shape,size,grp⟩ := ok
  have sh : [ranked r].all (shaped n k (r.a+r.menu.input.e)) = true := by simp [shape]
  obtain ⟨hk,_,len,_⟩ := shaped_ok sh (ranked r) (by simp)
  change k ≤ r.a at hk
  change r.menu.input.fs.length ≤ 4 at len
  have h := gather (_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a) (min u b) y
    (path T r k u a b (lo r.group) (hi r.group) y) (pathCost r (k+u))
    (fun ws hw => path_le T r k u a b _ _ y _ ws hk size grp (by omega)
      (fun i hi' => OnePool.raw_valid sh (r:=ranked r) (by simp) hw hi') pay)
  simpa only [menu,collect_paths r _ _ _ len] using h

def physical (T : Table) (k u a b : ℕ) (lo hi : ℕ → ℕ) (y : ℕ) (rs : List FourthMenu) :=
  (rs.map (menu T k u a b lo hi y)).sum

theorem physical_le (T : Table) (n k u a b : ℕ) (lo hi : ℕ → ℕ) (y : ℕ)
    (rs : List FourthMenu) (ok : rs.all (valid n k u a b) = true)
    (pay : ∀ r ∈ rs, Paid T r (k+u) (lo r.group) (hi r.group)) :
    physical T k u a b lo hi y rs * 2^144 ≤ row (k+u) (min u b) y rs := by
  have h := gather rs (min u b) y (menu T k u a b lo hi y) (menuCost (k+u))
    (fun r hr => menu_le T n k u a b lo hi y r (List.all_eq_true.mp ok r hr) (pay r hr))
  simpa only [physical,scatter_row,totalCharge,collect_menus] using h

#print axioms physical_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
