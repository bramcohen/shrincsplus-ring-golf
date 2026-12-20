import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,30,30⟩
def factors := Factors.ofNum 5432 10352 6137

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d5451ee98c8b94100d5451ee98c8b9410000000000000000000d7451ee98c8b94100d7451ee98c8b9410000000000000000000d9451ee98c8b94100d9451ee98c8b94100d19666a3efae79200d1451ee98c8b94100d39666a3efae79200d3451ee98c8b94100d59666a3efae79200d5451ee98c8b94100d79666a3efae79200d7451ee98c8b94100d99666a3efae79200d9451ee98c8b94100db9666a3efae79200d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨649,65538,0xd5bf80de9713501000000000000000000000000000000000000d722bd521a6629a000000000000000000000000000000000000d74eef27d450e8500d90461ad1e8d13a00d3fa360364deb4800d95b8ae2d93d6a300d551f5e7505b5db00d9cf2c103da591800d5c00294744973300db336abddcec3b300d7246029b003fdb00db8eac5647f613100d75b0f29006a78700db9b1a8a970ceb100cfa6bfd6eb679ff000000000000000000000000000000000000d918b56081a6b91000000000000000000000000000000000000d96c940cde5c145000000000000000000000000000000000000d9a359e7d38f42600d766fadb280c44b00d73db791569569700d7df1afb1e09f2800d7a81fcfd5624b000d93f1c61197adbb00d91907552a2badd00d9a702287cb27f600d96ea5544bed05e00db106152653961800d9b2ac594ec990000db05323887a79e900d1c03dda536ca1c⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨927,65538,0xd9821398f18236600d93f848fce669ff00d9a22f72e7bd7ea00d9570caf884b9d400d9b1a3ef9de45a300d958bf4c3eee54700d99d2b2efe0308b00d92f70af0b6f45700d9311e7a395de9200d722f2035b5f04700d31cbd615cea85c00cdadd9bb7a88357⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨452,69813,0xd79abff5ce9e1b400d7a0d976b694c5600d7a4db03bbdfaef00d5ca1f50e565e9300d5f507d8f119c0800d706bd577f7734e00cf26eda536c23ac00d1df582c70ce1ca00d349bc8578cc56500dd574a864e9c24700d92b6379803f66a00dd388daf144c08b00d90bdcf79db6cb200dd061c8f40609b400d7a795b72c43cac00db7e9ccf08681af00d70e7f288537daa00d99049a3526266200d380db405042dbf00d1c2ac959c483da00c90573f68c592f300d79bdbe323cc22e00d7a1f5640bc2cd100d7a5f6f1110db6a00d5cbc034533a36400d5f6a8bc5eee0d800d7078dc936615b63acf2f2cffab6579f00d1e2c2b981c5cde00d34b71cc01482ef00dbe40d2940b3eb600d92c167c42dafbd00dbba335e0232e2100d90c8340811e82300db741507573274a00d7a8b1a48171d2700db10f0a87d7ec0000d70f4f9a3c2201200d91ed933daa6f3100d3829086d8beb4900d12dd286597b8e400c90d9684d2fddb0⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨638,77701,0xd56b0f3b646600400d570f8e54d353810000000000000000000d35bf1d35a56f1500d37c9ebfc3af6c90000000000000000000cb9cd0340c9ff4200cf19dbf705b318000db9b0f2ea04ba8000d758ffce7d8388f00db4e2724d79199800d711ee6ca736c5800d9eb9be4649de4400d5750d385e7098c00d936357277e1af500d392241d01be17200d710de9747a097f00cfaca82ca7c49a900cd68c6e67a5f99500c516d2d3810cb920000000000000000000d56d2e45d87ab0a00d5731b382d2f8f60000000000000000000d35e7f3c061f64f00d37f3cde783b8990000000000000000000cbaac876a0ab5d600cf1da7814f7226800db23ef2c6b0aa4f00d75abbebbd77e9e00d9dcb0e959e45f200d7135fd2f66ad2100d95fde8124bbe1b00d57731c7d13d33200d7be6fae970e00700d394ccd6663176000d58ab92c20d07d000cfb0c6251d4f72f00cd04b15b98c2f9900c5130dfdd710802⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨675,83230,0xd30f4899046603c000000000000000000000000000000000000cfdb404115d1aff000000000000000000000000000000000000c9466070b4ff77a00d9747131d0aedfc00d5308deb08c8af300d9198bd87fcc7bb00d3bfc38dfc52d5800d77b8f465d55cf000d3135165e6d8f9900d5aeac504b7a5dd00d10234a8ca5131b00d34339585bad81700cb803766b0e83b600c9885ff9900a5e100bfe0591fe8bd840000000000000000000000000000000000000d311d0a5c868798000000000000000000000000000000000000cfe08f8d452d994000000000000000000000000000000000000c95041f23352a0700d909c6f829d2bf500d53305284eb332a00d793d4d5c55554600d3c391e5d04b4e600d7113e036e7ba5000d315de60b38f4f800d538026b4ae1eb900d104f2ed71b706800d1d7f0cc5f54f7300cb86281b540da2300c91fa5e9bc30fef00bfe6b23df5a9dfa⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨750,87531,0xd594741aa6575d400d1c9fb7b5e759a500d522ee5178f0c3500d13d0f46c0d278000d36e373c760864c00cf64b219d69832d00d17a22a713d81d700cd2020e9de0823100cddd1ada706dc5800c700dda06f83b4f00c50902de79cc48400bb465392370b532⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨632,91513,0xcb767165729a98c00cb8310a4708c99d00cb8b5ad513e4df100c7a77610b7c5e7800c7f8f29184320a500c913b04c9bd54503abf34e877e8a195700c1b5853714c35ab00c32a4658b8723d800d37a38f76fb8be300cf29d30eca2315400d3011ee3f9e75c000cd8541f04254da800d12be8b0ed34ea800cb9100aa89aee7400cf146f0dfdff85d00c9226b860380c3900cb181ee4125dcff00c35af03a6da272d00c127a21365348e100b79ea651c0caac800cb799c6243ba90500cb863ba141ac91500cb8e85d1e504d6900c7ad00282a7f34a00c7fe7ca8f6eb57500c91675585531eb93abf4ec6b3acf480200c1be09407f33dda00c32e885d6daa7f000d37b3850c67b73700cf2bd546ae909c600d30386c513f87bc00cd87fb08a19dbaf00d13081603ede6ee00cb942ba75aceded00cf1c2660ec7d87e00c9253091bcdd6a200cb2a04b46e1ea5b00c35f323f22dab4500c1358d6e54c03f400b7a99f9c5572935⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨663,94779,0xc7936e666d0d52400c7a0e7c78c7ba6a0000000000000000000c3cd05b2b59e2a600c512aa18036a4b60000000000000000000bbc5ab0ed1c29de00bf0e366bb5a68f200cfbba619af364d100cb5851b65596dc200cf22ebbc1dbec4100c9b1188ecb397a500cd4644a15210a8400c7aa4beef470bb300cb264d6719c548e00c5302cfb44cc7f000c746ef5086a751500bf912a51d1aa5f400bd5e8aea0e06c0100b3e2dcc530a9c6b0000000000000000000c79a919080655ce00c7a81db2a7c61130000000000000000000c3d8a7874ed699a00c518b3da83e59c80000000000000000000bbf683359347e5900bf18eba96f5606b00cfbded3f0f82b0b00cb5d44f3a7059b300cf2673a1d98de2a00c9b7a72f17d513500cd4bfecba1fc3ff00c7b18ea0f8c431700cb2e769330453f500c5365ad0139b98d00c756ce6232b04f700bf9cad09f9344a700bd6db916791f9b900b3f83b3c81a4519⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨694,96480,0xc3b7d56a42fb487000000000000000000000000000000000000c112e94ca4ab685000000000000000000000000000000000000b963fc16120731b00cbe77fd006960ba00c777888460494c200cb3a77851dfb57900c5d0cf63f9ccfa900c95be1a2157109f00c3c38acbadabe9400c7394d95fd26d2200c13e56861e4cd2500c366e343c60274300bb7847fe741fdf100b983ae6af1decec00afc67b3f4cf7a96000000000000000000000000000000000000c3cc800d626bd7d000000000000000000000000000000000000c124846ca850735000000000000000000000000000000000000b9aa8c085108ca300cfade4f5b1ced0c00c786128e1ab048900cf154ee5a33064600c5e3b927f0c18c700cd32c638ae686e900c3d859ab61088fb00cb14482b03fcfbb00c1506634da3c1d500c73c7ae903dca9f00bb9c2b1898d426000bd55df0ececa3ae00b1100d0b6fbc085⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1658,97252,0xcbcb85da776df4700c3aafaaf4f7c3f300cb26025d9acfec500c3072c79bafd2f400c941c5416910e9e00bffd6761247297d00c71bf8d426a569600bd5c5244a9271f700c3334253820ef0e00b75b1c77b1f625900b93cb3e45d82bd700abfa5581899b58b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨976,119814,0xbdf7776a233ff7c00bf063e75c8d891000bf0d25ab68f405400b9bc16624f2f08400bb095b51b8a933b00bb22092ece6f89d3ab139392a99a367600b38b9cbf650a75c00b50d0e22a2838c200c937a4fa9f449a800c36b95ca5b0d94200c7437ccf583b15100c1682d28b35e98b00c51b352d4b161b800bf11d9a8552578000c18c454c09b927a00bb31b245c50f67b00bd46d38e524429500b538a90567eaca100b33ea31a63568f100a92da13fb10aed6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨295,116784,0xb9f5afde3fc306e00bb04acae9e4cc680000000000000000000b5db40e6ad1217f00b71c5235ecb115d0000000000000000000ad97add9f535faf00afd9a977fd8c91800c52101b83ce7e7700bf4d3a346e19e5d00c3339e5aa178c1a00bd53131099e5e3800c116480b70bfab000bb0b8c63816d7ea00bd9a8157f1813d200b73b8a00954fc9f00b97fc82a5f5fb7700b1628204de938db00af477c9fbdabc4000a5450f054093e8b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨327,114937,0xb707f3c1e1cc694000000000000000000000000000000000000b316e38d9dc832b000000000000000000000000000000000000ab2d204f494ae7200c117c9c89002fa600bb4290910fca88e00bf2f1cb88ca44ef00b94ee101ec13e7900bd19040f1691c1700b70fcf3b7f9d1b600b9ab5ebc5a6084a00b344807c2f095f900b5a049e7e10b29900ad41fe3a1b55e4100ab5c5f9a3a010d600a125f5fcacaf7d7⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨360,114025,0xbd1ad90710f749300b744aba8862a93300bb34ae39db6afd900b5538e7e263311b00b91faa48623528400b3140b7e489c48800b5b0de63e3bd9f000af37dfac8dbdf1900b18d2e94a4ee23800a7bc15af884989e00a74001228d88cfb009b9a0a4e67803b0⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨324,114661,0xadf576ff43cacf300af0480247faf57400af0aea7e79067af00a9bcaf2c35e13c200ab0a7169943d91900ab239233879f5b93a9ffb34dad603bd000a371c50313e6ccd00a3fb3d38967e6d400b92309d46fd277300b34a6e8716db48c00b73aa7cf53edaee00b15541def61a9a900b51f4eb6a4035fb00af0f496ac613bb700b19da0ae13bce1300ab338437eb650f800ad4f480be3028b800a527af92ab879c100a30d50fdf93eda300990bdc52abd7c82⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨268,115562,0xa9fbac0de1bea3300ab075c5371c4bbe0000000000000000000a5d5e3d1cbbd3ba00a71a3057bcf5d0400000000000000000009d718cf933f7d87009fbef7b4ece95e400b52690e9ed5270a00af4ac0732ca594500b33c65dfebbb3b100ad53aecd1f5da5600b1208ac2143a82300ab0e0366ddd955a00ada81bcad85888a00a739c8cad3e065d00a980f82f4799f7400a14fe35a27aa12a009f3d70def6e8777009532c73d93daa80⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨291,115719,0xa70b1e602a26a24000000000000000000000000000000000000a31216cf4f295770000000000000000000000000000000000009b1a0c66d76deea00b12a9aab21becfa00ab4cf50008a345a00af40eaf9fa8fc9900a956bc15145996200ad267e1228f2fcb00a712e6c1c7c1c6e00a9b7e63527b54d500a33ff5cf9bc225400a59fe69896ee603009d325a534aa96fd009b5b8b50bb28bf700911a9b889603f77⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨315,115791,0xad32ac74b06fb3300a7538248c769a1600ab494f06b0dfd6e00a55d2a4456164bb00a92d632399b57a200a31661e8ccbe95300a5bb9cb662f4b7b009f32441f861f74c00a18ca98c745cbf20097a6f521f81eabf009743ef69eb83812008b8f62edbb5746d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨262,116812,0x9df890d2ecbe785009f06223b475d8d5009f0c9a7d93e2a1a0099b6029e75d7aef009b065023c649ac7009b1efd43ad87fe73a8ffeb29ee85d626009367241477911470093ea120879338da00a93c3f9c3e8d79300a35a378ee7fd39800a74f80e3596637600a15eb5aaf50fac500a52c3fd9c969772009f1102e3811223700a1a6f86525bb348009b2ea5e297e08eb009d4f5ab5cd50b9f00951d19a652342f4009316de31128d2b80089107dedef2770f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨210,117754,0x99fee477db6bde2009b0909ca2eff476000000000000000000095d10785c0e4b75009716f64aff216c6000000000000000003a8d7b6a037c1b872008fb942062c593e500a53f078219bad83009f59e396d10062a00a3504b527dd887c009d5c8c0c3d4aa2d00a12cdb78ee3e9ec009b0fbcfa2d4affd009db1cfc5df8099000973605ea22c32080099830d947bf3b640091485789f4fd608008f4ebb30c1a200900853cbb911718bc3⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨238,117787,0x970d65001ca0b5c0000000000000000000000000000000000009310fb3a3ef2abd0000000000000000000000000000000000008b23b703e0c20b800a1423643ca32344009b5b8bc404d1005009f5447abe34d7e100995f8bd815aed1b009d32e922e3787ad0097153abb2eaf9040099c31689abb4a7100933e282ff5ec1a10095a5698e76f6c6b008d31a5cd96654b4008b70f86b8bcf8bf0081282e6bbdcf612⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117676,0x9d4a26b2e1ab2e90097623b3d82a08f8009b5cf87568cfa73009566ade43b2ea2b00993aa71a50b83f0009319fcb422519910095c950cbd4ed3bf008f33a4be7e1ea98009196e33b845b5900087b6c4bdd78a68400874f3f00b375458007ba5409724680c0⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,118261,0x8dfc1f65ce7fab6008f079d40917d2e5008f0dfd4aa63ef390089b9bd243cff848008b06d410b8ca2ea008b1e8c7443b330e007f7cd6d15d74e9e00835c02b328f62400083daab0b58d5af200994cf6c0e0a9573009363ee39c3f8c0c00975c80c04de4777009163b54d1b10c9e0095343604c3ea81a008f12361445f0cb80091adb5a1697a4b1008b2d74a7c22e939008d532686e81dc69008515800494beacc00813b3afbb8e5b150071bbfeef9fe2526⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118842,0x89ec87d78ce0b700089ff4ac04ea310d000000000000000000085b2677412fe396008706a384886d09700000000000000000007b24fa73a32a36e007f5c730c992d37e009540b2c98646356008f55a4e33085d9a00934e3f8810ab101008d544a941084ce8009127961f3c6f947008b061cecf72bef8008da3c60ea77f803008724894d339cecd008969b445946742c00811755e05272bbb00777c54561625daa00693b3bca4fd86fe⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,118837,0x85e99dbb96f708f00000000000000000000000000000000000081ce99a63f7c4410000000000000000000000000000000000007720e7fe33b36cc00913371043cc223f008b4784085b6d331008f40b6abf72a093008946c35fe5c633d008d1c7c00e3186af0085f873fd7980e3c0089961ac7c9be079008312d99b5db2d1a00855fcbd88608a7c007b9554292915b41006d503654ca6662400000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,119070,0x8d264434dd6070100873936e1b513fc3008b31c5c7e6bca34008536bcff69326ea00890c1cbdd3ea1440081d5b1ad0f66011008570ea72755072f007dca3e23b5bd4ac008118bc45284ab5200734fc2f993f16a80000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,120794,0x7d63f2a26732b8f007d79aa133026c0d007d85f5d9260aaa10077b283775ba110f0079275250caf3a1600794dc119a9f11b600699ee18e41fe45f006dfb5654ffc7c19006f5b43fcaf838a100891310d3576e94e008322f4e52ec23a2008717d4eec958695008118c21c07065650083d48f3c94ba064007d8e56ad561469100812386311da875000796608c5396eac1007b348b1c61b6d57006f929978864ae4c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,123442,0x7924a1b6f74c3e30079362a2fd751be10000000000000000000733b79a9dca29ed0073c8a8321b4c45600000000000000000006538818a4896559006b05933d3d7af110083e4503966ef94e007dfb713cf3296440081e0c54be00c2df007bdc063010d8858007f854212fd40156007941c45ad07b9c1007bd5a9b9b133dba00750fc4d8574a9940077096aa25cf2a3a006b9f25e4c33f8de0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,125738,0x73df0b3aeca17d80000000000000000000000000000000000006f11bd5b5a6787500000000000000000000000000000000000061423f16c10e2e1007f94f61b06714530079a4d90ecc8fe53007d8a148f399e26200778213854bfd014007b36ff364a1081c0073f762baebfb61d00776e5bf0844db10006f88ac5d6bf684f0071b75db2a3648a6006738b503e2e65240000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,127746,0x7b44c3536f8513500754f1dc71ad2a1400793661c2a9e81b200732d03eae0b4e180075dcbcf922e47d0006f785dfe248a66300730ce3de7f26da80069e9ce39986d31a006d3bc0c439370e6005d813cfc2140b060000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 15836891850893122962588743271794608208245265156653095265004173

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
