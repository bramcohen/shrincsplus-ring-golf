import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N62

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,62,26⟩
def factors := Factors.ofNum 4275 5201 4442

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d346b0ea93fffca00d346b0ea93fffca0000000000000000000d546b0ea93fffca00d546b0ea93fffca0000000000000000000d746b0ea93fffca00d746b0ea93fffca00cf985d2538fffbd00cf46b0ea93fffca00d1985d2538fffbd00d146b0ea93fffca00d3985d2538fffbd00d346b0ea93fffca00d5985d2538fffbd00d546b0ea93fffca00d7985d2538fffbd00d746b0ea93fffca00d9985d2538fffbd00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨53,65538,0xd5d1d25e25d0358000000000000000000000000000000000000d72f73466750d96000000000000000000000000000000000000d761fdc583537db00d90ee886bce4d6900d507437715953f700d96999003daed4500d55f8935eee830e00d9e21fb3e38b90a00d5d25414030658a00db408a8f3fb4b0f00d731161dfceead800dba2401b050a8eb00d76e1dc6af6d0de00dbbdceb3ded533c00d1e4630032d248b000000000000000000000000000000000000d72343c31773f24000000000000000000000000000000000000d77b3d49d45a8a1000000000000000000000000000000000000d7b9416040d3fa600d5774c471eee63b00d5496aa7c8f94b000d5f4e394a0448f300d5b7c413c98e42900d74dc7387ce457c00d723961d160db9400d7bb3b3febd55a000d77d511fb2c542300d91f4149c26789200d7c8a6c3bde330000d91e7e655faff0000d306e5719e50517⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨150,65538,0xd79fee6ab87555000d7574a5c229ab5d00d7c48f1ff522dbb00d772929ea0ee1f900d7d96ece454d2f600d77899b213bad8800d7cbcb4acd56c3500d7548d5677f57ad00d768515b87656ed00d57673ac382cfb100d36b31725f86a2700cf7b7fedf8c5b7c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69008,0xd5ee3c89c51710f00d5f4e65154b96c300d5f9469ffa01c5d00d52bcb5db6227fc00d543df5b874bb5e00d55197840a304da00cf697752eeb8a0800d18a4d0b92bf3ad00d1fe3715f045af300db86cf94407524800d75607ef6e4166900db693fc004ac9af00d7375f52fcec8e000db36908e2d346f500d5fc41e1f9190cf00d9da044aab5138200d55a4c3499470f800d9129ed87f80c1b00d32293ec37740c500d36d9af8cd601fb00c97c37caf20fc1a00d5eb26bd01b828100d5f1d084915a83600d5f630d336a2dd000d529752505bc85f00d5418922d6e5bbf00d54f414b59ca53a00cf5e9c95f192d7900d184dfad142c56600d1f8c9b771b2cab00d914a38209fad8500d754175d801c7a500d9007906a3d571400d735941dbcc38e900d7ba324fc4e521e00d5f92c1535ba24100d752c2f70fba44800d557f5fbe8e115700d588f2d0c4a06f800d31fdd3cf82a9a400cfe37301381dfbe00c96513546162c05⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨616,76210,0xd3e9b2306fb8a6000d3f0ae7e0d916f80000000000000000000d302368003f452200d31642dc01b66650000000000000000000cd063766a8a07d500cf034b7411c41a400d9fee2d1268a0e400d5afb1def3c0dd600d9a952ef5da315c00d5601970e38d68b00d944219ba50ab1800d3f57f2291c429e00d7afd176662c21400d3236c9f11f399500d5a28c9c003cad700cf69d9dcf2dfa4a00cdfdea51dc2872800c5c4173f12ef8750000000000000000000d3e2b06aab2f54100d3e9a3967c34bd90000000000000000000d1fa8cd6fcd14da00d3113acca4b97820000000000000000000cbe40845d19d00500cdf0b7b15e3869d00d76c154a81a287600d5aa7f1a7e428f100d73044126b06bcc00d55ba653097834d00d5d118e5ec5b01900d3ee6e024626af200d53728b4d68d36600d31e555837d917000d32e7467fc44a4f00cf5e674d455966500cb6383359ea40c500c56d89dfa1ef072⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨489,81417,0xd1975d92ca76722000000000000000000000000000000000000cf86fa9fe70c7f8000000000000000000000000000000000000c9b6ed096007ac100d7ffe5461cf06db00d3a61fdef8b04eb00d78d839a225869d00d33fc150b2886ef00d71658db6e2119900d19c9c4d18258fe00d54dba10ab2c44c00cfa2823f4846fea00d314cfa1babebef00cb84ced32f64b8a00cb343467867fde100c1c2adddbbb54af000000000000000000000000000000000000d18ca029d03d373000000000000000000000000000000000000cf78bbc3c499c31000000000000000000000000000000000000c98461a8a40118f00d56e74fbfac57cc00d39d727ccd0bc5600d51dd9e03d3b33e00d3389b0ddf657f100d391aa62df3ebce00d191cef26b0855b00d1e43a1bdd5efdb00cf93f1dcf138df300cf93c5534c3864f00cb68b04c6c5a8bf00c7b20c86c848c4f00c16932c3be902e7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨433,85643,0xd334a69c4285d9d00d1503fea0b6c56d00d1c891de6cd25ec00cfde92e0171c5d200d12b5fda7eb98b000cf199f4add6225d00cf493699e7cbe4a00cbed8f18106bf0300cbd9b86660f0b7900c7349e9a46a1b9000c3eabb3f5c242ac00bd2d5cb5f13818f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨297,89467,0xcb4b3473d83f05f00cb552b9ee6e7f8800cb5bb727aebed4200c7ae41df92570cd00c7f40cb4066593600c90de87d5498d857abfe96232196e73600c321df510f97f8000c381685eb4e891100d32e3098f0276a200cde01cfa9ce123f00d1a6154bee3560a00cd4399ca7cfddc400d1008c5eb8288d300cb602caf703e4a600cdfa6354bb2365300c91a86823377f6700cb2fe1d54facc2a00c3bbe04a450ca0a00c309d89541567c300b9b7d23d405459b00cb4c057f880445400cb55fcaa96ad37f00cb5c88335e8413900c7afc71e7a1e69100c7f591f2ee2cefb00c90eab1cc87c8687abff2970d9e3e60700c323627048ed46c00c382eb7dee3ddfd00d1854b60daa330b00cde11d570c8fe7500d111885fdb8790800cd444911ab261c200cf4e3cc0960180600cb60fdbb200389c00cd4d4016701df1100c91b4921a75ba4900c9995978de288db00c3bd63697e61ef700c1624f6e7e6348200b9bc3c3693648c0⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨409,92294,0xc792ec29ce9e44200c79e6221d12cfa80000000000000000000c50f1faa240180500c537a625c177ac90000000000000000000bd9ed7e70249f5100bf903f11f0372f600cf87c4599c82f9b00cb334e8c80e278800cf094cf7ad04fcf00c9913d1a3a8b82200cd38d0ca79220c700c7a65bc02fb8f0d00cb317d2a8fb472000c552a4d1bbdd91a00c78cb15f23c6d8400c11957118a83e2000bf7340c7c811fe400b725a50b47de7860000000000000000000c794a5cf811eeef00c7a0209d0f87b950000000000000000000c5104d49e2179ff00c538e35fde4bf870000000000000000000bd9c61359fcaf6000bf9147088304db200cdf9cd5fdd8764f00cb3498af777763500cd58a632aba3f4c00c992e95da5b775300cb98322d19f01ec00c7a81d868fdea7500c991ca9a12399bb00c553ebf287ce41d00c7083e55ba26af900c119ff89c03ab6700bdf25bbfcbc5a5700b716056b60a0a09⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨462,93502,0xc3f19c769e11222000000000000000000000000000000000000c16abe59797d733000000000000000000000000000000000000bb6310b47b91ab000cbe1c81be4ac58c00c777e57e6b83cf900cb42a4946bcde1500c5e5cc2934d46c400c979a8a3247dc9400c3fc830c65f8d9800c771b14eb7fb0e400c195a1b0f83d2c300c3e855ecf442b0000bd31dce372806aa00bbcb4643fc8e24000b350ef579f52fea000000000000000000000000000000000000c3fe3583da70242000000000000000000000000000000000000c1759cb3b92318a000000000000000000000000000000000000bb75fa3863e049c00cf116250f3ee5c000c780b972c5fb61c00cd6e29d790f87eb00c5f133489b409dd00cbac99aa6601e0b00c504927d4198ab600c9a38f415e3c23800c1a09a9730d13bc00c7151a62094aa7600bd3c7abbeab65d800bf049ccb2c1b98200b3495b41544d0f3⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨968,93946,0xcb4a56dc3361b3d00c3d977da6ebb0d100c9b83bb782944a200c330cee19e668b200c7ff89b513037ea00c13d5a395f9644700c5ec9db97b4023500bdeba9b2bdae91e00c3364470307330e00b946e7dc52777b100bb23e25b4876e6a00af8a564bcb988a0⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨590,99670,0xbd9283d175eb79f00bd9f4845ec87cc200bda7aae69e802ff00b9eccde743a5bfe00bb1c44d84c599c500bb31d84b03a230700b3504341ad634b600b5555a25060bade00b5bef871c8c0a9900c709efb22bce91b00c16c6d220ab92a700c54da6d7e5c9c8500bfb88e2fffbdbd500c36bd035223556000bdad61624a0135e00c146d7af99e4de100bb3f89466f121ee00bd7b95b9afbf80d00b5ff9c1be7b2cfc00b5848faf1727e2a00ad25a75ab590d66⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨315,100786,0xb9f19188b9c88a100b9ffbf4b30e02c00000000000000000000b743a05fc1b7ef000b770a3ffc823f390000000000000000000b106f5d0a58494700b1dc6fb029d65a800c34b250a1672fa300bdbd4d880ce408b00c19bac1991bab2c00bd0b2a8c8479c6200bfc00aac38351f100bb04cf7b3805a3a00bd9a5aabe40998e00b78e97beef2812700bb02c58b483d71500b349f9b8a60943c00b302be670eb086500a9655958d08bf39⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨368,100933,0xb73da5a7b5877ef000000000000000000000000000000000000b3be7239c705ab8000000000000000000000000000000000000adbbd305e99c8f300bf9b1c773eb863c00bb122996d02b9a000bdff57d6246289d00b949af7c84f21a700bd17bead288015b00b744620315394a000bb02d1140c83d6f00b3ef3a5da2bc24400b7495872f8a57ca00af6f209b09e5cf700af3b3ac162462dd00a5920e12071b23b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨438,101142,0xbd0350468f5e30600b756879fd8b032800bb41a2e8c781d8800b59a8ee4d7a9ff000b95dda7cac1f9f200b3903a7391f534a00b73dcbcefd3dc5700b12447709a8bde800b37eff9e95b53c100ab6de214a10239f00ab68ffec80cab9700a19633056258566⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨291,102230,0xafc3becf56207f800afd1e8691d4594f00afdb3599f7e020f00ad0e8563209f6e600ad37d9e2f8376fd00ad4f6682c3e04ee7aa55fe55eab45e0b00a76ad3aed1f6d3a00a7dc16ae7012db400b948ff4d1411d2c00b3ac29945aa646300b792a391a1912aa00b1f92ec4e49be2200b5acd8deabc1d9d00afe18be40bec01d00b378954ca204cf100ad5e580f3e3141000afaadca9ffea37b00a910b3ee4f5f36c00a7b1c8dc7f7c1b9009f3339ca93fa9b6⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨272,103077,0xad1878fe764fba800ad2065b80f89d730000000000000000000a965ab11e11270a00a996ed22a51a9690000000000000000000a325d2fadff9f7d00a5034e8679e4f2700b596eba1e0de77300b10609e9f7d1c1500b3eed45e9faf4bc00af3398259ef657500b3077ad930419d400ad25ea3c4104f2600afd84181ef0bfdc00a9b7b2ca7e8402700ad236cc32da993100a565666b3a0e7f600a529feca14d04f5009b929461e0de9ff⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨331,103100,0xa968104d9970edf000000000000000000000000000000000000a5f1d8fd5e735b70000000000000000000000000000000000009ff970b9bc7656a00b1f9ecf8d8a386000ad43a0adedcdae800b134209c57cd0bd00ab7d270f9af541100af4a51ad628090d00a96fa16a695f14100ad2bb24d939db2100a713b43de14ce0900a97755060cd84d500a1973a0877e70f500a1767d4f76ac16b0097d07ecd4859590⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103183,0xaf3fe106179244400a995d94803b383700ad85194edb33a9500a7dd305c6cc45c900ab9f843203c6a8a00a5c93028526364d00a97369e7b50b7f100a349d09f744fd3600a5bbd09eab2b4c9009da4cc63f1eec91009db36776fe032230093c0dabe2cc5a62⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103804,0xa1f6ecf04d8239c00a30334f7b1f4e4000a3085ffcb958518009f2913c3d81253a009f560f61faa8991009f6f7d663edb7f300970a3c128164a7f009977907e8d12bb70099f108df98471e000ab853fa05db593b00a5ebdb03abf009700a9d463e86d9052900a51d49dcff61c2d00a7eae5df449551400a30bcc21db0f8d000a5a85c3abb6915a009f7f78a0dc0a8b200a1d8d68c98a5e65009b1f09cdf15ffa600993041a0896cc18008d024427abd85c6⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104419,0x9f1dacf17fdc33d009f264c34563c98800000000000000000009b571e5a29fcaf8009b8c6d82832ce65000000000000000000091d350415140435009588b2eb77c60d300a7ba6160261ca5e00a3167956da388fa00a708b61f2cc442e00a14177dbbb34b4900a5149477bc95b49009f2c36cd5872f9000a1e2b2a4ecadec2009baf5ea0e525f8b009f182c0fc9f85cd00972cf0d6f0a833a00916763cfecd4e82008544e1a505fcec0⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104682,0x9b451e4c876cddc000000000000000000000000000000000000979120a592c401d0000000000000000000000000000000000008dd5c080f4f73f000a3f1659b029a9bf009f38c0983bca41700a328a9bb6806929009d67be93fe8134800a1343f74879929a009b4cd0c1c697a59009f092c5c2be8fde0097c8745023e313c009b2402356e76f200091cb34e2821304400892c8fa0f77482800000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105568,0xa112ec56e2f87b4009b5882ffcfa6501009f43f56b33e7d42009986286fd9d33e7009d4839ee38234f300975b60bf1a7fcd0009b0a5ef571672680093a41237be0e5aa0095ee59c01c2e28c008b10f7f9536d81a0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108012,0x93227cbb36b20b50093328c66b5b15aa00933ba4712a21496008dac5209392646a008f1db8e30ff99fd008f40f41a1848c860081514a9d036db5d00859c74eff25c20600871a523859fc310009d219f58d9a75070097676f2ca18b5e4009b4ae2b1381c778009587b25d01d440400993c0d3ec423378009341d6b8cb1c1020095c8ed9b54c1f7a008f573601e82f4ca00912a65de6fb7e130087474e86372ecb30000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111316,0x8dfe2a2b49dc0cc008f0cc2a799ae69f00000000000000000008956b39c5388dfe0089daa1b50fc697b00000000000000000007bfc1fdc197b0db0081a950036f33b03009917e4303380ea2009356e3acede24450097351dda3b04ac50091678847344238300951a323ac19f225008f15d355279bb8b0091870598071e50f008b15ee1c2182dea008d1344f2125bae3008351822bc1b8d9a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113962,0x89bca9f71601d0d0000000000000000000000000000000000008543da5bea5da3a0000000000000000000000000000000000007905fb24ce3e3530093f847b5ee35432008f31be176c627c200930fafbcdeb4ccc008d380f6fe1d9718008fe1c42e0a625d80089d09b47d0cf6f4008d4657b53d915e90085b585ef67cc31b0087e69d744033e03007dfc738e7230c460000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115906,0x8fb0c41360f82cc008b046ecbd48c8f4008dc9c79892c058d0089045622102fe4d008b8ba045684db6d0085759bce3c3088e008901e2ab4cde8460081312dc7bf57ee900836f1a902fc10ba007539313b0e631370000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 211458382645471489061685086444841963966784106413273967401051923907

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N62
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
