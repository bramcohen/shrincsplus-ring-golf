import Uniform2754RimArithmeticScaleAdaptiveBuild
import Uniform2754RimArithmeticScaleJobInterface2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive.Support511
open Pool
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
private def claims : List Claim := eval% buildClaims (sorted jobs11)

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
private def rTree : RTree := eval% buildRTree claims

def right219 : Endpoints := rTree.get 9 0
def right223 : Endpoints := rTree.get 9 1
def right249 : Endpoints := rTree.get 9 2
def right250 : Endpoints := rTree.get 9 3
def right251 : Endpoints := rTree.get 9 4
def right253 : Endpoints := rTree.get 9 5
def right254 : Endpoints := rTree.get 9 6
def right255 : Endpoints := rTree.get 9 7
def right459 : Endpoints := rTree.get 9 8
def right463 : Endpoints := rTree.get 9 9
def right465 : Endpoints := rTree.get 9 10
def right466 : Endpoints := rTree.get 9 11
def right467 : Endpoints := rTree.get 9 12
def right469 : Endpoints := rTree.get 9 13
def right470 : Endpoints := rTree.get 9 14
def right471 : Endpoints := rTree.get 9 15
def right475 : Endpoints := rTree.get 9 16
def right479 : Endpoints := rTree.get 9 17
def right489 : Endpoints := rTree.get 9 18
def right490 : Endpoints := rTree.get 9 19
def right491 : Endpoints := rTree.get 9 20
def right493 : Endpoints := rTree.get 9 21
def right494 : Endpoints := rTree.get 9 22
def right495 : Endpoints := rTree.get 9 23
def right496 : Endpoints := rTree.get 9 24
def right497 : Endpoints := rTree.get 9 25
def right498 : Endpoints := rTree.get 9 26
def right499 : Endpoints := rTree.get 9 27
def right500 : Endpoints := rTree.get 9 28
def right501 : Endpoints := rTree.get 9 29
def right502 : Endpoints := rTree.get 9 30
def right503 : Endpoints := rTree.get 9 31
def right505 : Endpoints := rTree.get 9 32
def right506 : Endpoints := rTree.get 9 33
def right507 : Endpoints := rTree.get 9 34
def right509 : Endpoints := rTree.get 9 35
def right510 : Endpoints := rTree.get 9 36
def right511 : Endpoints := rTree.get 9 37
def right2139 : Endpoints := rTree.get 9 38
def right2143 : Endpoints := rTree.get 9 39
def right2169 : Endpoints := rTree.get 9 40
def right2170 : Endpoints := rTree.get 9 41
def right2171 : Endpoints := rTree.get 9 42
def right2173 : Endpoints := rTree.get 9 43
def right2174 : Endpoints := rTree.get 9 44
def right2175 : Endpoints := rTree.get 9 45
def right2187 : Endpoints := rTree.get 9 46
def right2191 : Endpoints := rTree.get 9 47
def right2193 : Endpoints := rTree.get 9 48
def right2194 : Endpoints := rTree.get 9 49
def right2197 : Endpoints := rTree.get 9 50
def right2198 : Endpoints := rTree.get 9 51
def right2203 : Endpoints := rTree.get 9 52
def right2207 : Endpoints := rTree.get 9 53
def right2217 : Endpoints := rTree.get 9 54
def right2218 : Endpoints := rTree.get 9 55
def right2219 : Endpoints := rTree.get 9 56
def right2221 : Endpoints := rTree.get 9 57
def right2222 : Endpoints := rTree.get 9 58
def right2223 : Endpoints := rTree.get 9 59
def right2224 : Endpoints := rTree.get 9 60
def right2225 : Endpoints := rTree.get 9 61
def right2226 : Endpoints := rTree.get 9 62
def right2228 : Endpoints := rTree.get 9 63
def right2229 : Endpoints := rTree.get 9 64
def right2230 : Endpoints := rTree.get 9 65
def right2233 : Endpoints := rTree.get 9 66
def right2234 : Endpoints := rTree.get 9 67
def right2235 : Endpoints := rTree.get 9 68
def right2237 : Endpoints := rTree.get 9 69
def right2238 : Endpoints := rTree.get 9 70
def right2239 : Endpoints := rTree.get 9 71
def right2267 : Endpoints := rTree.get 9 72
def right2271 : Endpoints := rTree.get 9 73
def right2297 : Endpoints := rTree.get 9 74
def right2298 : Endpoints := rTree.get 9 75
def right2299 : Endpoints := rTree.get 9 76
def right2301 : Endpoints := rTree.get 9 77
def right2302 : Endpoints := rTree.get 9 78
def right2303 : Endpoints := rTree.get 9 79
def right2379 : Endpoints := rTree.get 9 80
def right2383 : Endpoints := rTree.get 9 81
def right2385 : Endpoints := rTree.get 9 82
def right2386 : Endpoints := rTree.get 9 83
def right2387 : Endpoints := rTree.get 9 84
def right2389 : Endpoints := rTree.get 9 85
def right2390 : Endpoints := rTree.get 9 86
def right2391 : Endpoints := rTree.get 9 87
def right2395 : Endpoints := rTree.get 9 88
def right2399 : Endpoints := rTree.get 9 89
def right2409 : Endpoints := rTree.get 9 90
def right2410 : Endpoints := rTree.get 9 91
def right2411 : Endpoints := rTree.get 9 92
def right2413 : Endpoints := rTree.get 9 93
def right2414 : Endpoints := rTree.get 9 94
def right2415 : Endpoints := rTree.get 9 95
def right2416 : Endpoints := rTree.get 9 96
def right2417 : Endpoints := rTree.get 9 97
def right2418 : Endpoints := rTree.get 9 98
def right2419 : Endpoints := rTree.get 9 99
def right2420 : Endpoints := rTree.get 9 100
def right2421 : Endpoints := rTree.get 9 101
def right2422 : Endpoints := rTree.get 9 102
def right2423 : Endpoints := rTree.get 9 103
def right2425 : Endpoints := rTree.get 9 104
def right2426 : Endpoints := rTree.get 9 105
def right2427 : Endpoints := rTree.get 9 106
def right2429 : Endpoints := rTree.get 9 107
def right2430 : Endpoints := rTree.get 9 108
def right2431 : Endpoints := rTree.get 9 109
def right2433 : Endpoints := rTree.get 9 110
def right2434 : Endpoints := rTree.get 9 111
def right2435 : Endpoints := rTree.get 9 112
def right2437 : Endpoints := rTree.get 9 113
def right2438 : Endpoints := rTree.get 9 114
def right2439 : Endpoints := rTree.get 9 115
def right2443 : Endpoints := rTree.get 9 116
def right2447 : Endpoints := rTree.get 9 117
def right2449 : Endpoints := rTree.get 9 118
def right2450 : Endpoints := rTree.get 9 119
def right2451 : Endpoints := rTree.get 9 120
def right2453 : Endpoints := rTree.get 9 121
def right2454 : Endpoints := rTree.get 9 122
def right2455 : Endpoints := rTree.get 9 123
def right2459 : Endpoints := rTree.get 9 124
def right2463 : Endpoints := rTree.get 9 125
def right2464 : Endpoints := rTree.get 9 126
def right2465 : Endpoints := rTree.get 9 127
def right2466 : Endpoints := rTree.get 9 128
def right2467 : Endpoints := rTree.get 9 129
def right2468 : Endpoints := rTree.get 9 130
def right2469 : Endpoints := rTree.get 9 131
def right2470 : Endpoints := rTree.get 9 132
def right2471 : Endpoints := rTree.get 9 133
def right2473 : Endpoints := rTree.get 9 134
def right2474 : Endpoints := rTree.get 9 135
def right2475 : Endpoints := rTree.get 9 136
def right2477 : Endpoints := rTree.get 9 137
def right2478 : Endpoints := rTree.get 9 138
def right2479 : Endpoints := rTree.get 9 139
def right2480 : Endpoints := rTree.get 9 140
def right2481 : Endpoints := rTree.get 9 141
def right2482 : Endpoints := rTree.get 9 142
def right2483 : Endpoints := rTree.get 9 143
def right2484 : Endpoints := rTree.get 9 144
def right2485 : Endpoints := rTree.get 9 145
def right2486 : Endpoints := rTree.get 9 146
def right2487 : Endpoints := rTree.get 9 147
def right2489 : Endpoints := rTree.get 9 148
def right2490 : Endpoints := rTree.get 9 149
def right2491 : Endpoints := rTree.get 9 150
def right2493 : Endpoints := rTree.get 9 151
def right2494 : Endpoints := rTree.get 9 152
def right2495 : Endpoints := rTree.get 9 153
def right2507 : Endpoints := rTree.get 9 154
def right2511 : Endpoints := rTree.get 9 155
def right2513 : Endpoints := rTree.get 9 156
def right2514 : Endpoints := rTree.get 9 157
def right2515 : Endpoints := rTree.get 9 158
def right2517 : Endpoints := rTree.get 9 159
def right2518 : Endpoints := rTree.get 9 160
def right2519 : Endpoints := rTree.get 9 161
def right2523 : Endpoints := rTree.get 9 162
def right2527 : Endpoints := rTree.get 9 163
def right2537 : Endpoints := rTree.get 9 164
def right2538 : Endpoints := rTree.get 9 165
def right2539 : Endpoints := rTree.get 9 166
def right2541 : Endpoints := rTree.get 9 167
def right2542 : Endpoints := rTree.get 9 168
def right2543 : Endpoints := rTree.get 9 169
def right2544 : Endpoints := rTree.get 9 170
def right2545 : Endpoints := rTree.get 9 171
def right2546 : Endpoints := rTree.get 9 172
def right2547 : Endpoints := rTree.get 9 173
def right2548 : Endpoints := rTree.get 9 174
def right2549 : Endpoints := rTree.get 9 175
def right2550 : Endpoints := rTree.get 9 176
def right2551 : Endpoints := rTree.get 9 177
def right2553 : Endpoints := rTree.get 9 178
def right2554 : Endpoints := rTree.get 9 179
def right2555 : Endpoints := rTree.get 9 180
def right2557 : Endpoints := rTree.get 9 181
def right2558 : Endpoints := rTree.get 9 182
def right2559 : Endpoints := rTree.get 9 183

def routes := payload claims

private theorem order_ok : sorted jobs11 = lines claims := by
  apply eq_of_beq
  decide +kernel

private theorem ready_c0 : ((claims.drop 0).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c1 : ((claims.drop 32).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c2 : ((claims.drop 64).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c3 : ((claims.drop 96).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c4 : ((claims.drop 128).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c5 : ((claims.drop 160).take 24).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_end : (claims.drop 184).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel

private theorem ready_ok : ready claims = true :=
  ready_of_drop0 (ready_drop_step (by decide) ready_c0 (ready_drop_step (by decide) ready_c1 (ready_drop_step (by decide) ready_c2 (ready_drop_step (by decide) ready_c3 (ready_drop_step (by decide) ready_c4 (ready_drop_step (by decide) ready_c5 ready_end))))))

theorem routes_ok : Covers [5,4,3,2] (1, 1) routes := by
  apply covered bank5 bank3 (1, 1) _ ready_ok
  rw [jobs11_eq, order_ok]

#print axioms order_ok
#print axioms routes_ok
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive.Support511
