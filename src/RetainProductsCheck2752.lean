import RetainProducts2752

namespace RetainPacked2752.Products
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 65536

def trial := corr 3 5 (fun j => j*j+2) (fun j => j+7)

theorem trial_corr : sample trial 0 6 = [202,224,246,268,290,312] := by decide +kernel

theorem trial_dots : sample (dots 5 trial) 0 6 =
    [7297541388683268408,7325185151098100160,7352932621910625792,
     7380784187085582336,7408740234014457856,7436801151520735232] := by decide +kernel

theorem trial_zero : product (fun _ => 0) (fun i => i+1) 3 5 4 = 0 := by decide +kernel

end RetainPacked2752.Products
