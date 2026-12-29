import RetainTariff2752

namespace RetainPacked2752.Products
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

def trialFee := tariffNum 1 2 2 3 2
  (fun v i y => 1+v*5+i*2+y) (fun v j => 1+v+j*3) (fun j x => (x+2)^2+j)

theorem trial_fee : sample trialFee 0 4 =
    [293225219287275717701019648,294969218125861270593290240,
     296722536135134499530473472,298485219454636596439023616] := by decide +kernel

end RetainPacked2752.Products
