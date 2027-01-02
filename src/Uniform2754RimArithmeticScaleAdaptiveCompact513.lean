import Uniform2754RimArithmeticScaleAdaptiveBuild
import Uniform2754RimArithmeticScaleJobInterface2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive.Support513
open Pool
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
private def claims : List Claim := eval% buildClaims (sorted jobs13)

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
private def rTree : RTree := eval% buildRTree claims

def right91 : Endpoints := rTree.get 9 0
def right95 : Endpoints := rTree.get 9 1
def right121 : Endpoints := rTree.get 9 2
def right122 : Endpoints := rTree.get 9 3
def right123 : Endpoints := rTree.get 9 4
def right125 : Endpoints := rTree.get 9 5
def right126 : Endpoints := rTree.get 9 6
def right127 : Endpoints := rTree.get 9 7
def right139 : Endpoints := rTree.get 9 8
def right143 : Endpoints := rTree.get 9 9
def right147 : Endpoints := rTree.get 9 10
def right151 : Endpoints := rTree.get 9 11
def right169 : Endpoints := rTree.get 9 12
def right170 : Endpoints := rTree.get 9 13
def right171 : Endpoints := rTree.get 9 14
def right173 : Endpoints := rTree.get 9 15
def right174 : Endpoints := rTree.get 9 16
def right175 : Endpoints := rTree.get 9 17
def right177 : Endpoints := rTree.get 9 18
def right178 : Endpoints := rTree.get 9 19
def right179 : Endpoints := rTree.get 9 20
def right181 : Endpoints := rTree.get 9 21
def right182 : Endpoints := rTree.get 9 22
def right183 : Endpoints := rTree.get 9 23
def right219 : Endpoints := rTree.get 9 24
def right223 : Endpoints := rTree.get 9 25
def right249 : Endpoints := rTree.get 9 26
def right250 : Endpoints := rTree.get 9 27
def right251 : Endpoints := rTree.get 9 28
def right253 : Endpoints := rTree.get 9 29
def right254 : Endpoints := rTree.get 9 30
def right255 : Endpoints := rTree.get 9 31
def right331 : Endpoints := rTree.get 9 32
def right335 : Endpoints := rTree.get 9 33
def right337 : Endpoints := rTree.get 9 34
def right338 : Endpoints := rTree.get 9 35
def right339 : Endpoints := rTree.get 9 36
def right341 : Endpoints := rTree.get 9 37
def right342 : Endpoints := rTree.get 9 38
def right343 : Endpoints := rTree.get 9 39
def right347 : Endpoints := rTree.get 9 40
def right351 : Endpoints := rTree.get 9 41
def right361 : Endpoints := rTree.get 9 42
def right362 : Endpoints := rTree.get 9 43
def right363 : Endpoints := rTree.get 9 44
def right365 : Endpoints := rTree.get 9 45
def right366 : Endpoints := rTree.get 9 46
def right367 : Endpoints := rTree.get 9 47
def right368 : Endpoints := rTree.get 9 48
def right369 : Endpoints := rTree.get 9 49
def right370 : Endpoints := rTree.get 9 50
def right371 : Endpoints := rTree.get 9 51
def right372 : Endpoints := rTree.get 9 52
def right373 : Endpoints := rTree.get 9 53
def right374 : Endpoints := rTree.get 9 54
def right375 : Endpoints := rTree.get 9 55
def right377 : Endpoints := rTree.get 9 56
def right378 : Endpoints := rTree.get 9 57
def right379 : Endpoints := rTree.get 9 58
def right381 : Endpoints := rTree.get 9 59
def right382 : Endpoints := rTree.get 9 60
def right383 : Endpoints := rTree.get 9 61
def right385 : Endpoints := rTree.get 9 62
def right386 : Endpoints := rTree.get 9 63
def right387 : Endpoints := rTree.get 9 64
def right389 : Endpoints := rTree.get 9 65
def right390 : Endpoints := rTree.get 9 66
def right391 : Endpoints := rTree.get 9 67
def right395 : Endpoints := rTree.get 9 68
def right399 : Endpoints := rTree.get 9 69
def right403 : Endpoints := rTree.get 9 70
def right407 : Endpoints := rTree.get 9 71
def right416 : Endpoints := rTree.get 9 72
def right417 : Endpoints := rTree.get 9 73
def right418 : Endpoints := rTree.get 9 74
def right419 : Endpoints := rTree.get 9 75
def right420 : Endpoints := rTree.get 9 76
def right421 : Endpoints := rTree.get 9 77
def right422 : Endpoints := rTree.get 9 78
def right423 : Endpoints := rTree.get 9 79
def right425 : Endpoints := rTree.get 9 80
def right426 : Endpoints := rTree.get 9 81
def right427 : Endpoints := rTree.get 9 82
def right429 : Endpoints := rTree.get 9 83
def right430 : Endpoints := rTree.get 9 84
def right431 : Endpoints := rTree.get 9 85
def right433 : Endpoints := rTree.get 9 86
def right434 : Endpoints := rTree.get 9 87
def right435 : Endpoints := rTree.get 9 88
def right437 : Endpoints := rTree.get 9 89
def right438 : Endpoints := rTree.get 9 90
def right439 : Endpoints := rTree.get 9 91
def right459 : Endpoints := rTree.get 9 92
def right463 : Endpoints := rTree.get 9 93
def right465 : Endpoints := rTree.get 9 94
def right466 : Endpoints := rTree.get 9 95
def right467 : Endpoints := rTree.get 9 96
def right469 : Endpoints := rTree.get 9 97
def right470 : Endpoints := rTree.get 9 98
def right471 : Endpoints := rTree.get 9 99
def right475 : Endpoints := rTree.get 9 100
def right479 : Endpoints := rTree.get 9 101
def right489 : Endpoints := rTree.get 9 102
def right490 : Endpoints := rTree.get 9 103
def right491 : Endpoints := rTree.get 9 104
def right493 : Endpoints := rTree.get 9 105
def right494 : Endpoints := rTree.get 9 106
def right495 : Endpoints := rTree.get 9 107
def right496 : Endpoints := rTree.get 9 108
def right497 : Endpoints := rTree.get 9 109
def right498 : Endpoints := rTree.get 9 110
def right499 : Endpoints := rTree.get 9 111
def right500 : Endpoints := rTree.get 9 112
def right501 : Endpoints := rTree.get 9 113
def right502 : Endpoints := rTree.get 9 114
def right503 : Endpoints := rTree.get 9 115
def right505 : Endpoints := rTree.get 9 116
def right506 : Endpoints := rTree.get 9 117
def right507 : Endpoints := rTree.get 9 118
def right509 : Endpoints := rTree.get 9 119
def right510 : Endpoints := rTree.get 9 120
def right511 : Endpoints := rTree.get 9 121
def right2059 : Endpoints := rTree.get 9 122
def right2063 : Endpoints := rTree.get 9 123
def right2065 : Endpoints := rTree.get 9 124
def right2066 : Endpoints := rTree.get 9 125
def right2067 : Endpoints := rTree.get 9 126
def right2069 : Endpoints := rTree.get 9 127
def right2070 : Endpoints := rTree.get 9 128
def right2071 : Endpoints := rTree.get 9 129
def right2075 : Endpoints := rTree.get 9 130
def right2079 : Endpoints := rTree.get 9 131
def right2089 : Endpoints := rTree.get 9 132
def right2090 : Endpoints := rTree.get 9 133
def right2091 : Endpoints := rTree.get 9 134
def right2093 : Endpoints := rTree.get 9 135
def right2094 : Endpoints := rTree.get 9 136
def right2095 : Endpoints := rTree.get 9 137
def right2096 : Endpoints := rTree.get 9 138
def right2097 : Endpoints := rTree.get 9 139
def right2098 : Endpoints := rTree.get 9 140
def right2099 : Endpoints := rTree.get 9 141
def right2100 : Endpoints := rTree.get 9 142
def right2101 : Endpoints := rTree.get 9 143
def right2102 : Endpoints := rTree.get 9 144
def right2103 : Endpoints := rTree.get 9 145
def right2105 : Endpoints := rTree.get 9 146
def right2106 : Endpoints := rTree.get 9 147
def right2107 : Endpoints := rTree.get 9 148
def right2109 : Endpoints := rTree.get 9 149
def right2110 : Endpoints := rTree.get 9 150
def right2111 : Endpoints := rTree.get 9 151
def right2139 : Endpoints := rTree.get 9 152
def right2143 : Endpoints := rTree.get 9 153
def right2169 : Endpoints := rTree.get 9 154
def right2170 : Endpoints := rTree.get 9 155
def right2171 : Endpoints := rTree.get 9 156
def right2173 : Endpoints := rTree.get 9 157
def right2174 : Endpoints := rTree.get 9 158
def right2175 : Endpoints := rTree.get 9 159
def right2187 : Endpoints := rTree.get 9 160
def right2191 : Endpoints := rTree.get 9 161
def right2193 : Endpoints := rTree.get 9 162
def right2194 : Endpoints := rTree.get 9 163
def right2195 : Endpoints := rTree.get 9 164
def right2197 : Endpoints := rTree.get 9 165
def right2198 : Endpoints := rTree.get 9 166
def right2199 : Endpoints := rTree.get 9 167
def right2203 : Endpoints := rTree.get 9 168
def right2207 : Endpoints := rTree.get 9 169
def right2217 : Endpoints := rTree.get 9 170
def right2218 : Endpoints := rTree.get 9 171
def right2219 : Endpoints := rTree.get 9 172
def right2221 : Endpoints := rTree.get 9 173
def right2222 : Endpoints := rTree.get 9 174
def right2223 : Endpoints := rTree.get 9 175
def right2224 : Endpoints := rTree.get 9 176
def right2225 : Endpoints := rTree.get 9 177
def right2226 : Endpoints := rTree.get 9 178
def right2227 : Endpoints := rTree.get 9 179
def right2228 : Endpoints := rTree.get 9 180
def right2229 : Endpoints := rTree.get 9 181
def right2230 : Endpoints := rTree.get 9 182
def right2231 : Endpoints := rTree.get 9 183
def right2233 : Endpoints := rTree.get 9 184
def right2234 : Endpoints := rTree.get 9 185
def right2235 : Endpoints := rTree.get 9 186
def right2237 : Endpoints := rTree.get 9 187
def right2238 : Endpoints := rTree.get 9 188
def right2239 : Endpoints := rTree.get 9 189
def right2267 : Endpoints := rTree.get 9 190
def right2271 : Endpoints := rTree.get 9 191
def right2297 : Endpoints := rTree.get 9 192
def right2298 : Endpoints := rTree.get 9 193
def right2299 : Endpoints := rTree.get 9 194
def right2301 : Endpoints := rTree.get 9 195
def right2302 : Endpoints := rTree.get 9 196
def right2303 : Endpoints := rTree.get 9 197
def right2305 : Endpoints := rTree.get 9 198
def right2306 : Endpoints := rTree.get 9 199
def right2307 : Endpoints := rTree.get 9 200
def right2309 : Endpoints := rTree.get 9 201
def right2310 : Endpoints := rTree.get 9 202
def right2311 : Endpoints := rTree.get 9 203
def right2315 : Endpoints := rTree.get 9 204
def right2319 : Endpoints := rTree.get 9 205
def right2321 : Endpoints := rTree.get 9 206
def right2322 : Endpoints := rTree.get 9 207
def right2323 : Endpoints := rTree.get 9 208
def right2325 : Endpoints := rTree.get 9 209
def right2326 : Endpoints := rTree.get 9 210
def right2327 : Endpoints := rTree.get 9 211
def right2331 : Endpoints := rTree.get 9 212
def right2335 : Endpoints := rTree.get 9 213
def right2336 : Endpoints := rTree.get 9 214
def right2337 : Endpoints := rTree.get 9 215
def right2338 : Endpoints := rTree.get 9 216
def right2339 : Endpoints := rTree.get 9 217
def right2340 : Endpoints := rTree.get 9 218
def right2341 : Endpoints := rTree.get 9 219
def right2342 : Endpoints := rTree.get 9 220
def right2343 : Endpoints := rTree.get 9 221
def right2345 : Endpoints := rTree.get 9 222
def right2346 : Endpoints := rTree.get 9 223
def right2347 : Endpoints := rTree.get 9 224
def right2349 : Endpoints := rTree.get 9 225
def right2350 : Endpoints := rTree.get 9 226
def right2351 : Endpoints := rTree.get 9 227
def right2352 : Endpoints := rTree.get 9 228
def right2353 : Endpoints := rTree.get 9 229
def right2354 : Endpoints := rTree.get 9 230
def right2355 : Endpoints := rTree.get 9 231
def right2356 : Endpoints := rTree.get 9 232
def right2357 : Endpoints := rTree.get 9 233
def right2358 : Endpoints := rTree.get 9 234
def right2359 : Endpoints := rTree.get 9 235
def right2361 : Endpoints := rTree.get 9 236
def right2362 : Endpoints := rTree.get 9 237
def right2363 : Endpoints := rTree.get 9 238
def right2365 : Endpoints := rTree.get 9 239
def right2366 : Endpoints := rTree.get 9 240
def right2367 : Endpoints := rTree.get 9 241
def right2379 : Endpoints := rTree.get 9 242
def right2383 : Endpoints := rTree.get 9 243
def right2385 : Endpoints := rTree.get 9 244
def right2386 : Endpoints := rTree.get 9 245
def right2387 : Endpoints := rTree.get 9 246
def right2389 : Endpoints := rTree.get 9 247
def right2390 : Endpoints := rTree.get 9 248
def right2391 : Endpoints := rTree.get 9 249
def right2395 : Endpoints := rTree.get 9 250
def right2399 : Endpoints := rTree.get 9 251
def right2409 : Endpoints := rTree.get 9 252
def right2410 : Endpoints := rTree.get 9 253
def right2411 : Endpoints := rTree.get 9 254
def right2413 : Endpoints := rTree.get 9 255
def right2414 : Endpoints := rTree.get 9 256
def right2415 : Endpoints := rTree.get 9 257
def right2416 : Endpoints := rTree.get 9 258
def right2417 : Endpoints := rTree.get 9 259
def right2418 : Endpoints := rTree.get 9 260
def right2419 : Endpoints := rTree.get 9 261
def right2420 : Endpoints := rTree.get 9 262
def right2421 : Endpoints := rTree.get 9 263
def right2422 : Endpoints := rTree.get 9 264
def right2423 : Endpoints := rTree.get 9 265
def right2425 : Endpoints := rTree.get 9 266
def right2426 : Endpoints := rTree.get 9 267
def right2427 : Endpoints := rTree.get 9 268
def right2429 : Endpoints := rTree.get 9 269
def right2430 : Endpoints := rTree.get 9 270
def right2431 : Endpoints := rTree.get 9 271
def right2433 : Endpoints := rTree.get 9 272
def right2434 : Endpoints := rTree.get 9 273
def right2435 : Endpoints := rTree.get 9 274
def right2437 : Endpoints := rTree.get 9 275
def right2438 : Endpoints := rTree.get 9 276
def right2439 : Endpoints := rTree.get 9 277
def right2443 : Endpoints := rTree.get 9 278
def right2447 : Endpoints := rTree.get 9 279
def right2449 : Endpoints := rTree.get 9 280
def right2450 : Endpoints := rTree.get 9 281
def right2451 : Endpoints := rTree.get 9 282
def right2453 : Endpoints := rTree.get 9 283
def right2454 : Endpoints := rTree.get 9 284
def right2455 : Endpoints := rTree.get 9 285
def right2459 : Endpoints := rTree.get 9 286
def right2463 : Endpoints := rTree.get 9 287
def right2464 : Endpoints := rTree.get 9 288
def right2465 : Endpoints := rTree.get 9 289
def right2466 : Endpoints := rTree.get 9 290
def right2467 : Endpoints := rTree.get 9 291
def right2468 : Endpoints := rTree.get 9 292
def right2469 : Endpoints := rTree.get 9 293
def right2470 : Endpoints := rTree.get 9 294
def right2471 : Endpoints := rTree.get 9 295
def right2473 : Endpoints := rTree.get 9 296
def right2474 : Endpoints := rTree.get 9 297
def right2475 : Endpoints := rTree.get 9 298
def right2477 : Endpoints := rTree.get 9 299
def right2478 : Endpoints := rTree.get 9 300
def right2479 : Endpoints := rTree.get 9 301
def right2480 : Endpoints := rTree.get 9 302
def right2481 : Endpoints := rTree.get 9 303
def right2482 : Endpoints := rTree.get 9 304
def right2483 : Endpoints := rTree.get 9 305
def right2484 : Endpoints := rTree.get 9 306
def right2485 : Endpoints := rTree.get 9 307
def right2486 : Endpoints := rTree.get 9 308
def right2487 : Endpoints := rTree.get 9 309
def right2489 : Endpoints := rTree.get 9 310
def right2490 : Endpoints := rTree.get 9 311
def right2491 : Endpoints := rTree.get 9 312
def right2493 : Endpoints := rTree.get 9 313
def right2494 : Endpoints := rTree.get 9 314
def right2495 : Endpoints := rTree.get 9 315
def right2507 : Endpoints := rTree.get 9 316
def right2511 : Endpoints := rTree.get 9 317
def right2513 : Endpoints := rTree.get 9 318
def right2514 : Endpoints := rTree.get 9 319
def right2515 : Endpoints := rTree.get 9 320
def right2517 : Endpoints := rTree.get 9 321
def right2518 : Endpoints := rTree.get 9 322
def right2519 : Endpoints := rTree.get 9 323
def right2523 : Endpoints := rTree.get 9 324
def right2527 : Endpoints := rTree.get 9 325
def right2537 : Endpoints := rTree.get 9 326
def right2538 : Endpoints := rTree.get 9 327
def right2539 : Endpoints := rTree.get 9 328
def right2541 : Endpoints := rTree.get 9 329
def right2542 : Endpoints := rTree.get 9 330
def right2543 : Endpoints := rTree.get 9 331
def right2544 : Endpoints := rTree.get 9 332
def right2545 : Endpoints := rTree.get 9 333
def right2546 : Endpoints := rTree.get 9 334
def right2547 : Endpoints := rTree.get 9 335
def right2548 : Endpoints := rTree.get 9 336
def right2549 : Endpoints := rTree.get 9 337
def right2550 : Endpoints := rTree.get 9 338
def right2551 : Endpoints := rTree.get 9 339
def right2553 : Endpoints := rTree.get 9 340
def right2554 : Endpoints := rTree.get 9 341
def right2555 : Endpoints := rTree.get 9 342
def right2557 : Endpoints := rTree.get 9 343
def right2558 : Endpoints := rTree.get 9 344
def right2559 : Endpoints := rTree.get 9 345

def routes := payload claims

private theorem order_ok : sorted jobs13 = lines claims := by
  apply eq_of_beq
  decide +kernel

private theorem ready_c0 : ((claims.drop 0).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c1 : ((claims.drop 32).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c2 : ((claims.drop 64).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c3 : ((claims.drop 96).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c4 : ((claims.drop 128).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c5 : ((claims.drop 160).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c6 : ((claims.drop 192).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c7 : ((claims.drop 224).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c8 : ((claims.drop 256).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c9 : ((claims.drop 288).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c10 : ((claims.drop 320).take 26).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_end : (claims.drop 346).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel

private theorem ready_ok : ready claims = true :=
  ready_of_drop0 (ready_drop_step (by decide) ready_c0 (ready_drop_step (by decide) ready_c1 (ready_drop_step (by decide) ready_c2 (ready_drop_step (by decide) ready_c3 (ready_drop_step (by decide) ready_c4 (ready_drop_step (by decide) ready_c5 (ready_drop_step (by decide) ready_c6 (ready_drop_step (by decide) ready_c7 (ready_drop_step (by decide) ready_c8 (ready_drop_step (by decide) ready_c9 (ready_drop_step (by decide) ready_c10 ready_end)))))))))))

theorem routes_ok : Covers [5,4,3,2] (1, 3) routes := by
  apply covered bank5 bank3 (1, 3) _ ready_ok
  rw [jobs13_eq, order_ok]

#print axioms order_ok
#print axioms routes_ok
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive.Support513
