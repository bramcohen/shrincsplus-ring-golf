import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N54

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,54,26⟩
def factors := Factors.ofNum 4297 5341 4484

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34f7c238a8bdf900d34f7c238a8bdf90000000000000000000d54f7c238a8bdf900d54f7c238a8bdf90000000000000000000d74f7c238a8bdf900d74f7c238a8bdf900cfa35b2c6d2ed7800cf4f7c238a8bdf900d1a35b2c6d2ed7800d14f7c238a8bdf900d3a35b2c6d2ed7800d34f7c238a8bdf900d5a35b2c6d2ed7800d54f7c238a8bdf900d7a35b2c6d2ed7800d74f7c238a8bdf900d9a35b2c6d2ed7800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨65,65538,0xd5ccfe6f6f10f75000000000000000000000000000000000000d72c10db58391e9000000000000000000000000000000000000d75ccd58e9d615b00d90c2a9b721a63300d5049b8453db8aa00d965ed11194359200d55bf9cf194a58a00d9dd25ed97c7caa00d5cd80254c471a700db3d0f24158570e00d72db3b2edd6f2b00db9cef274c43e2900d768ed5a15efa5e00dbb3f9a17457b8600d196feb86cd91d8000000000000000000000000000000000000d72894bff4944da000000000000000000000000000000000000d781ddc47ad2140000000000000000000000000000000000000d7bf79be4fdde8900d57d7fca08bd78b00d54f85afc7dafbe00d5fd2620b9e01c900d5bfe59a0f2f17b00d753394f7dc904a00d728e9516ed5e1800d7c235828fe181d00d783ffeb3799f1200d92334c8658d53600d7cf4939d72efde00d91f365b3a2135400d1c2dbf31921847⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨176,65538,0xd7a306e1beb7fc500d75a17629e03df200d7c750b048dce4400d7750155d7c2c0b00d7db1a67613cab600d779dc080786cc000d7caeb9a32a398200d7531d8f5ff5aaa00d761cf8a8c8541900d567a279c2c1d4200d3304d49acd5a4400cf28bc5390ae23e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨420,69235,0xd5e24bd0276218600d5e8fb4bb51a33e00d5ed5f593c013aa00d51de918d8da94400d535e315e3a570a00d5438c6d76066d200cf2945497c62b1b00d161c0957e20bb600d1d11469d6005dc00db836d005aa6f2000d752b020df3f1e900db649245ca7a6fc00d732cee5cc68e1c00db30668936392b400d5f05d2882a0fda00d9cae0a2c1a401c00d54c37b7281531e00d902927a7b53ab600d30a9b45eb6f85000d31f7dc9109be8400c9269370507478d00d5dfc7c0810081500d5e6773c0eb89cb00d5eadb49959fa3900d51c06c541188ca00d53400c24be369100d541aa19de4465800cf20c619b18b56b00d15d80fd98b50de00d1ccd4d1f094b0400d919b0137ea25dc00d7511849ef4d60700d9040dd1b26557800d7315685bc8819000d7bd4f21c2eedc900d5edd918dc3f66a00d7510b9171d49f600d54a556390532a500d57c94e5a71eb8200d3087b79f8b9ae300cf87351fa7ce59900c916199a69ab3e6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨581,76631,0xd3ce6cec991ae0400d3d546f8d2a28b60000000000000000000d1db0917173605400d300f9c1fa7ac1c0000000000000000000cba636a9dc8257900cdc1a6b8f85728300d9edbb8ab86fc7d00d5a059be56051b200d99842fbc34283700d55101949bdde2f00d9340a5464bf43400d3da005309693b800d79438c069e74aa00d30dc3218445ba200d57d6b834d8f30300cf40f8f2d10bd4500cd8c4af0e7ff25200c555593b85e79e20000000000000000000d3c8e5da20fdc2600d3cfb873f05151e0000000000000000000d1d366db6b1827400d1fa2a9d2fe3a540000000000000000000cb8855d11d85c7e00cdb1674d4e0e0df00d76978545f6f9a000d59c2d4cefd24dc00d72c149f64c7e5800d54d74b5ae5718500d5c636f1218880000d3d46cbb53358ad00d52b64f66f17d2c00d309d269535d3ff00d31b78729e9118a00cf3872ba48a25da00cb1c50114beda7d00c51a51d0b5e1c87⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨477,81935,0xd174d78d62acb14000000000000000000000000000000000000cf5cce91459abc9000000000000000000000000000000000000c95a48455fd29c400d7e07b9009a1a1800d38b3a35bcf171f00d772435f6712cce00d328d54709c019800d700796090f62f400d179d87b5358cdb00d52eba3d71c932a00cf76dc266551d1b00d1e8256e9ec944900cb479c6af02a03300c9d20531413c19e00c14623bfdcaf357000000000000000000000000000000000000d16cab40d77326d000000000000000000000000000000000000cf5234a24b3290f000000000000000000000000000000000000c9364a8aca9fcde00d56164259c0e16c00d384786750f58f200d5119619fa6049000d32350966a5a1e300d37c568fcd1028100d1719f8e75fca1800d1c380c61df9c3600cf6c02a05a69ba300cf6e2dbdc544aff00cb33781977c7faa00c752f0a5cd3690600c10c66c5b53cf0b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨467,86201,0xd320f265b06974000d1334d8bd8407e200d1a7fd5d21ca66d00cfb1a7031d3911d00d112bf4863d457400cdf7358b777db3600cf28b88d7d74e9a00cbadbe8841b821f00cb9b7a518fd93fb00c5e514b318e36e500c36bcd6be7baf9800bb9c4f12fd1cd0f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨324,90112,0xcb1d4b6432eeba000cb2632a27d3b9a600cb2c0b939873eb100c762bd8f9c27f6a00c79f824cad3b1ad00c7c2225120838176abf5ffc8749ac27200c1b9a4a1b4fc5d900c327e6d2c2c592d00d30cf8b1e96af9100cdaa14ab6e51ca000d1746fcbbde228200cd1c557a759208800cfbebff2eef19fa00cb30076ed7ee3d300cdaf4bbf36117d700c7d81b1abf8566b00c9eb10038d0027100c355d9ef0e180c100c1713701198da6000b920439218bdf6e00cb1dfdf8a48353d00cb26e536eed034400cb2cbe280a0884e00c764024273bf67f00c7a0c6ff84d28c100c7c36703f81af2b6abf672dbf9389f5400c1bbf90d06bbd4800c32911086ba54e500d15fe6b43d695bb00cdaaf3d8613a54f00cfea5605d4e5ae500cd1ced024faf36700cf27ae97105994600cb30ba034982d7000cd20936ce0c464b00c7d95fcd971cd7f00c9515ea0f5b456700c3570424b6f7c7900bff4cb214b0196900b923487bdfed530⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨440,93095,0xc74dd3e0d3cd20f00c757d252726e2dc0000000000000000000c3ab856613f2f0200c3f07f7aac6f52a0000000000000000000bd1f039b1e73ad300bf269d53f5e6e1100cf51b167d659a7b00cb07f046168a63000cdc495ce4c6cc2c00c95474dc64751d900cd068c0c6da0b8200c75ec78b450653d00c9f40c00b01baf200c50f3f65eafb16500c7359ec2a73c9a900bfa4f3d96d67c2a00bdede8d3f47b94600b56f4b76479f15b0000000000000000000c74f4f35b5410a800c75951c8845d4fb0000000000000000000c3ada0c6e06376d00c3f2b4e37863cda0000000000000000000bd1ffde02f5444000bf27e2388ca288700cdbad4642b5834f00cb0909da3f0b00600cd2aa8cc1c8128000c955e234aa7d5e000cb5c27bd1ffaf1500c76049d1988193500c94e617073ff7ec00c510625caef0db500c5a445fb8b4716c00bfa670f51a7a26800bd511669114a22000b56a14ac954536d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨449,94447,0xc38c6a8d5fe9394000000000000000000000000000000000000c11415a95fadf23000000000000000000000000000000000000b9df5c70c5f7a5000cb9089be89f8bf800c7372f653ea2fe500cb090551b61825e00c58ca68d52d2e3100c930ba69e55a53200c395a54937f978900c722b2ca00a4e7500c137b861e5a808200c36fcb3f685b58a00bbb5395810a7ea100bb2c2dda28cdb3800b19debf9c238eb5000000000000000000000000000000000000c395dc14897261f000000000000000000000000000000000000c11c29750d42840000000000000000000000000000000000000b9fdf8efaa6870000cdcd692da720b5800c73de7bf43612f800cd314c48a92cc1600c595475d680b53f00cb5f0a3e8d5d95300c39f1e6e477b87400c94ee0c603cdf7100c13fe33e17acdf200c5a7b0bb034f7a900bbc580902ed351600bd59ccb2189136b00b19d0e81f71e7ec⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1012,94977,0xcb0c24cb7547ce800c37794110237e8c00c960ce25674753300c1dca779009068d00c7926c22e794f9a00bfe481e30bf2d7500c5795fd0344a14000bd68644a61448c700c1c625a99fc4a0600b7b1f13ddd839c900b96d7256661941c00adc4b90c29a4293⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨577,101163,0xbd28d8d9f6b621600bd32be927de089700bd393ea5c89da4a00b957f2ae1ef532f00b99008af9d4f1c400b9affdae8cc45526ab1a6c7bac4acc6a00b3b523423edcb3a00b521079eb451b2d00c5a0d17a30b190300c11b0cd48a789fd00c50110cfc7cf50700bf4fbd1fd7f090000c311bf37f90e70600bd3dac5ef92b7ca00bfdb93d7ed3b22d00b9c4450c667f2cb00bd03b02a11436fb00b54c270531191a200b3d89532f57dcd200ab4757aa88a5424⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨299,102289,0xb95e2f89451575800b968d3738e925590000000000000000000b5aeb38fdfcf1bb00b5efb07f057ee050000000000000000000af3f41d57d1621600b12686f36c0865900c1ef22cb1ac78eb00bd4a0f6c724965400c12e97a341ef19800bb8496c821b579d00bf41a153f64431d00b9703dab7244f4200bd1d20549db13e700b70d7df303bd02900b955066f54d66df00b19f3a8e311afac00b12a6e37b50b85000a78209896e06710⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨352,102424,0xb5abbbf5356ba2b000000000000000000000000000000000000b31e222ae9cfff9000000000000000000000000000000000000ad02872ab8d9a7300bf2500c843ac4af00b9839f9189d57c400bd66674f83b39e500b7c986bdd123c8200bb7f49b47c957ae00b5b57a66673cc0300b957ff657be85f300b3406b08666b0cc00b5a1da473a048e400adb8d283bf2251100ad5b43dedbfcb1500a39e1f2343c43ad⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨429,102569,0xbb60830b8d17aa700b5ce299291019cd00b9ae554d7f9d8cf00b5101ddffbc407000b7ca0533e369a3700b30218b1c11d8e400b593fabbb7bdcc700af68f4a47449ad500b1d0582a0167d8600a99d86d9b61dac300a975cbbf956bba3009f89ddf6a2f3f69⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨294,103618,0xaf159c67eb34b3a00af1ebe75476310b00af24be061fdbd2a00ab3c9bc5da2c0db00ab6fa65d110296d00ab8cbb875558d926aa367043a1675fc200a5894a61c197a6600a704a67d09256f400b7ab111ab104aa000b313f057dd91eea00b70150f350ae1b400b13ff8eab04442d00b50c326e692f08c00af28d431d2ac9db00b1c8f86ed074a3100ab9f2ff6a4ab8d900adeafd393b9b2e400a72bd26d46437f000a5abe4724b8f74c009d1a95d59eb1958⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨258,104449,0xab4a020246e555c00ab53e966b869a7c0000000000000000000a7902d4ff9b6b4e00a7cb9bab7be219c0000000000000000000a1265a1c41ff74700a30e04fd3f52d2c00b3f921cb0cbb1ad00af42fff702ac03000b32e7f9883d874300ad74c103ec1590c00b13b638b217f72d00ab5acfe73e70b5700af128d4eec02cb900a7f331070c39c9100ab43092d324133b00a37b4de761e5fda00a31ce7e242b3e05009968820266127b7⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨309,104446,0xa7962a31514ccfa000000000000000000000000000000000000a50c308e01d18f50000000000000000000000000000000000009de885dc3744df800b12c2c48e0ad1d500ab7d81130d4eec100af683b4d3b7f08d00a9b9e734702a6d000ad7a4c1d9bf7eb500a79f4c5cf8bda8500ab4dcd03843cd2a00a52bb3fbaeeb9a400a78fe9b502017dd009f9a9b5ce7528db009f582620ab2d55900959056a71077348⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104487,0xad6aba6f8345c8500a7c98489af2506700abb2e3f293cbde800a708a6dcd01408a00a9c71fdb385b2bd00a3ee3436b26f65200a78b835dce7f46300a155c6b934954b000a3c29108656d235009b8b707b3385a9b009b7893823d3a19400916926b2c5e4992⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105122,0xa1041b823508abc00a10c7a84a2e3d8200a11210a7a80179d009d248f9d1297d9d009d532cdda68a2e2009d6d86fadc619da0093c83b27cb0a96d009755e4decaad2770097c80b415afda1e00a9a7e42d978a77900a50a3da75cd84bb00a7f6b18c5d1d4dc00a32fcbd7d17559000a701fe5eb63518300a115c3bc7d46e2400a3b0c298770cb95009d7e1695ab6502e009fc804d3abc291800990838b597751860095e47cac27cfc2d00895f8d5cd9124b9⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105747,0x9d1d79a674d3363009d26888e9cb97ed00000000000000000009946cc4f9f0bdb300997cdfe2cf64b2500000000000000000008f823a810da3254009360a6b0f48978d00a5d0ed4ed1325cb00a122ef938bca68300a5122f18085a9d0009f4a61ea2ed656d00a318b133db3395d009d2cc15f1addccf009fdc34d53d398680099a059cf2ecfbc1009d082119d6738430095119d4972d4623008dee86a3cca4db6008188703ab64ddd9⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105954,0x993bb52197780b40000000000000000000000000000000000009576d03d4dc3c650000000000000000000000000000000000008b81bccd9c895b800a1f9195e93d8b59009d3bcb076fd264c00a12933fe02fd9cf009b65c82df4785b1009f2f37dec62cb1800994393b7ba18c3b009bfd7bb94721bb70095adeaeb26e2a9a00990f3d57ff1e032008f9b8c4dbdb7f1400856b5878d4ab36800000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106682,0x9f0ed1830f6d5d0009951a92329aa08e009d3b75c063c279f00977989c3763f230009b3acfef8cf7d97009549e007c3b8f0e0097f54513b46c887009183b0c7b7555550093c4cfa513accf60087c04c15afa9e9a0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108947,0x910e37b81c6c87900911d78387f6105c0091261af64d24bd6008b83979d4928f6e008d03d7838f5eea6008d245b7eb3a3c25007f14f7a5b44e180008352b08276a394d0083cfa8298688ab4009b1658ba64fbcf5009557f579e04915000993b020a0a935c0009372e4a5d79a05300972919f9b9e637600912bfd510439d970093a65a363a3b07a008d38e62f649eaac008f0a82e5b2a633c00850cc4b606492b60000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,112106,0x8bd350f440bdf6e008becfff562a399b0000000000000000000872e882597c972c0087a7a5bb8eb5475000000000000000000079a13f442aa882b007f5d3efb4876550009707d649f5e89a60091420857a43ef350095211c747bd51cc008f4eafb13b3b76500930511fbd9edd75008bfe0429e9224f2008f64163121063d10087f23509dc18c1b0089e345dba61c4730081152544bb104cd0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114696,0x8790fdf8138a19d000000000000000000000000000000000000831825978ab6aee00000000000000000000000000000000000075ae4090c803a960091d3a6d0e9b4e2e008d1a9001bc4d048008ff439ee291f09b008b1df7fec474518008db6b6197d658690087a382168132d80008b24334b1529bdb00837fdc7f005fcf10085a49c41f83d9e6007ba183fe71397bc0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116668,0x8d8b018ed2abd280087d9bfb87bc4205008b9eab9f412a5840085d55d57af7572c0089623a47fdfa0b700834b596dc0dd9db0085c58f9ee5bf69e007f04ead8ef9ee08008139dc8fa6e37820073012da6554c5850000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 63010861576302007474592265568454592259364235218424229269746287912

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N54
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
