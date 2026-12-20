import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N35

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,35,29⟩
def factors := Factors.ofNum 5247 9686 5916

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d53034380049d1d000000000000000000000000000000000000d73034380049d1d000000000000000000000000000000000000d93034380049d1d00d17c4146005c46500d13034380049d1d00d37c4146005c46500d33034380049d1d00d57c4146005c46500d53034380049d1d00d77c4146005c46500d73034380049d1d00d97c4146005c46500d93034380049d1d00db7c4146005c46500d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨492,65538,0xd7521f9b588b6be00d72adbf0a8b4c6900d7c34415a9c63dc00d78ef331ba4574e00d92c953dc71a62000d9085e8335fd46900d98e877abd415a600d95903a9d10622100db00d2bc807a6a100d99996e896bfdf000d9ef3ba938bdca900d1f31ca310de36e⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨357,65538,0xd9457cce02b0b9100d947d3860f3209100d9495cbec1d0f6800d90bf01045243cf00d918227138f49d900d91f1587f459e2200d31a78eb3d37bc400d576d84228d468300d5f5a2d67e9647e00dd4cf80abfafe8900d931db1a34d116c00dd6835e3cf7e12d00d94883936ab524000dd74f7cb601f95000d94a68a4f103e4000dd6274995c8fba400d9237e7a1e79b1900dd06b2150db326c00d7219de11a87f9c00d7007e1f8fd794e00cd4bf5829a5482500d946857069422cd00d948dc2875c37cc00d94a656128626a300d90ceefd787297f00d919215e6c42f8a00d920147527a83d300d32086827efd8e300d579df0dc9b751200d5f8a9a21f7930e00dbb2c66ac1dce7100d932bcf5097070900dbd70b64266ecff00d9497dd27bf3e8a00dbe8971c10aed8100d94b7147579557b00dbd1b0a57b4401e00d9247d6751c80cb00db590d7247d4a4800d7232146eaf96e300d53ece8d5c8cbac00cd5303c307fea59⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨316,69699,0xd798a22d1d9689000d79cd7d188ba2fb0000000000000000000d5e7347c89a73d800d702693403764ed0000000000000000000cfc0cf7e37c231800d1e7723aa4b443500dd4d4cf5f24e49d00d923072f96ef4fb00dd3054646fb134400d9053e67604269d00dd007fc74e37a9e00d79fbb05bde734a00db79c33da76769b00d70c08069a3f1e600d98f4c2bce19a6b00d35e94ed8aac34e00d1beb0dfb0bbec800c952b08afa21eb20000000000000000000d79b487e9d5282e00d79f8132592a9bd0000000000000000000d5ea7010e87e3df00d704113635a9b590000000000000000000cfc26b190d7919600d1e92eae80624f600dbb7ade0998e01700d924ce1d111af8c00db92ca3b19c8e2300d906e0e82cf84c700db5498293f5ece700d7a2667c3934b5300d9f8089385b21c600d70db684d34783d00d90b300ffae3c9900d35fbc2e9fb42cd00d1236dd4cddd99400c93b4e9385bcf3f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨299,77638,0xd56e2624fda0bb6000000000000000000000000000000000000d3715dc60f718aa000000000000000000000000000000000000cd7b5af0f9afcd500db985ac80ea448000d75711fea14e85a00db4c31ba0bd717700d71078afce4fa2700d9e82136a410c9500d572343f395147100d931b0dc78eddf100d388640fb561da800d704f14ffd4df3300cf673865c1f289200cdefbb7ae12781300c544639c6f18549000000000000000000000000000000000000d571054396f831c000000000000000000000000000000000000d3735d183bb1b22000000000000000000000000000000000000cd75079f81a5e9e00db0f5653fc6595a00d75a17b25da90cc00d9bb6bcdc94974900d712ccbc5ee54a500d94702f795b28e700d57519515163d4c00d79c04933e5d09600d38a7fc50fc940b00d561aac92f6718d00cf64a8c4936628b00cd49914ff149d0c00c52f0dbe7cde166⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨465,83625,0xd7edabd0d39b70f00d530646c35ca3d300d77501b9cfc4e8e00d3bbd03fa42d8f100d5f360c7d92fa5600d30bfb20038288900d516b3b40040dcf00cfdfb89833a105800d18e16ce083661f00cb210e8320317d100c93fae6b7df477e00bfe432a80cdcd83⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨518,88476,0xcf36d7bf68ac78200cf4053578338e8300cf468db75c4cc0900cb8bd6f922e1e9700cbcfacdf242b05900cbf653b9424605444c366e2843af068200c5f01cb5b67df9d00c751891e4c9498600d715bd6cec711c200d1bb662f9b44eec00d587ebdf86becf700d12de556923aa9e00d3e07f86a2c044200cf4acbf3ee6b6b000d1db1c717754e5b00cd076d522b5275700cf1615a1951024400c7884c3f8c01c0a00c57a44c104b61be00bd1566d45a5276c00cf397bd8cfaec1700cf42f770ea3b31800cf4931d0c34f09e00cb90d6626ff396800cbd4ac48713cb2b00cbfb53228f57b2344c384d59dbed799f00c5f9de9023ef06500c7566a0b834d1ea00d7090032ae1937100d1be7b65010d48f00d5783f4aa3327fa00d1300f1fe2cee6c00d3cfbd41b3323e000cf4d700d556db4600d1cf6625ad4630b00cd09ed06d1db4c000cf161de3eb5036900c78d2d2cc2ba46e00c572ebba4fed23500bd21e3290d61200⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨591,92066,0xcb6c98b9ee0c89100cb776702720a1ca0000000000000000000c7d5fb20e08c95b00c9117bc7d442a630000000000000000000c10c0b263b85e3100c3367496c8e785200d365c5494f4a40a00cf1902fa264c88a00d1e4e36ff59061000cd6ecae7707b32d00d11cc4a2effa70b00cb7eec50cc5a3a400cf126aec1a7693f00c92b2721751754300cb56441ae224ca600c3ca2c84d31db1100c1ba30499aacaa100b93c3be3ad7613e0000000000000000000cb7312c6880223f00cb7df0b18aa01210000000000000000000c7e173e34e9c7ba00c9176b722278a750000000000000000000c1274b303a0d20600c342e7bec00db0a00d356527aaa7265d00cf1d27671e48d7600d1d2e8dd8a63c3300cd7474554da460a00d113800012bae3f00cb8580a6c45f35200cf0bb7d6d32570e00c9313757035219400cb52c2bf1e2cfd600c3d78b1bdbf96ba00c1b4f86411d265400b94a4d753910038⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨629,93896,0xc7ac2c7b33d9afd000000000000000000000000000000000000c52706861c1437a000000000000000000000000000000000000bdac6b4390fe20300cfabcaf699c3cf200cb4d4957b9f538800cf1c94802131a0900c9ab1c2e53b6f6c00cd48a5d3952efc600c7b635e064f588600cb39a3bdee9839800c54e9dc203b932500c786f8ebaed654800bfb68a2ebf9b23f00bdee40698dd5f8300b532cd4a2aeb8d9000000000000000000000000000000000000c7b84719842fcba000000000000000000000000000000000000c531df8685d0b3d000000000000000000000000000000000000bdd9a42dfe3e30900cf99e4c7cd0c98400cb552c25f25b39f00cf12639439af7e600c9b5c8339b8cd2b00cd3e386ed9eeb6500c7c270d3fd6f32c00cb31ed4d8d8129700c559e647fb25ba000c781eab96a4efbe00bfce64b4cdedcc400bdea5edcf74e41100b5499db6672d553⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨844,94889,0xcf9f9dfcaa6a2fb00c792e585ca1a74800cf11543372f7d2d00c5ff2b898f3cc1300cd367dbda2507f400c502251d357a21800cb1f630b8e56a2000c175f7136d5629900c74ae88368a27ff00bb81aa93cb06da300bd8efafb7f0ad1700b1243dfb7c4e4fc⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1180,95903,0xc1019b88a12739400c10abe067f799f300c110bde13c5e79200bd27ab8df9ed71a00bd5c8d16da39e7400bd7aae97827376144b53ac4189bef82400b75d8cbc97208c300b7d4ef7c6b69e0400c925826512b2ebd00c3c55b2463eff8500c77d0eb3732e71b00c31a65d15fc576500c5a7a91f6718e7a00c114d43f46d100b00c37a5d5387a1eb300bd8dcd4dd0f0aa200bf930419b65c74100b90f00124cc0ccd00b729c9b50fd0fa300ada50279087cf6200c1019b88a12739400c10abe067f799f300c110bde13c5e79200bd27ab8df9ed71a00bd5c8d16da39e7400bd7aae97827376144b53ac4189bef82400b75d8cbc97208c300b7d4ef7c6b69e0400c925826512b2ebd00c3c55b2463eff8500c77d0eb3732e71b00c31a65d15fc576500c5a7a91f6718e7a00c114d43f46d100b00c37a5d5387a1eb300bd8dcd4dd0f0aa200bf930419b65c74100b90f00124cc0ccd00b729c9b50fd0fa300ada50279087cf62⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨502,96722,0xbd1a11f181ecf3c00bd23831567acbc70000000000000000000b954a64f240bf4c00b98fa117223483a0000000000000000000b1ae4ee480e2b3c00b3b95b947c7aebb00c540101aad6318400bfec8f65f8d422100c39c692205cba3700bf30b4f143f56a400c1c92af90ec391100bd2a19075475f0400bf9fed093f7d49000b9b6fe5def46a9400bbea91feeb5cf1600b540f9bef9227ca00b35275f013187b200a9d6fc5bdd7ab7e0000000000000000000bd1a11f181ecf3c00bd23831567acbc70000000000000000000b954a64f240bf4c00b98fa117223483a0000000000000000000b1ae4ee480e2b3c00b3b95b947c7aebb00c540101aad6318400bfec8f65f8d422100c39c692205cba3700bf30b4f143f56a400c1c92af90ec391100bd2a19075475f0400bf9fed093f7d49000b9b6fe5def46a9400bbea91feeb5cf1600b540f9bef9227ca00b35275f013187b200a9d6fc5bdd7ab7e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨556,96712,0xb93ee6c6a465d56000000000000000000000000000000000000b5a6c65706e7418000000000000000000000000000000000000af49d83ec2fb93d00c15ac7cfde1e6c900bd0ad8fa9658f3500bfbfb39b8c6572400bb4b49ec16c709000bdf3b16ba39d86200b94718a07dd048700bbcd5c7bef4206300b5e272f5e0723b200b9174916843d52a00b138cfce24d06b700af742fef12c670b00a5d1479585bc00d000000000000000000000000000000000000b93ee6c6a465d56000000000000000000000000000000000000b5a6c65706e7418000000000000000000000000000000000000af49d83ec2fb93d00c15ac7cfde1e6c900bd0ad8fa9658f3500bfbfb39b8c6572400bb4b49ec16c709000bdf3b16ba39d86200b94718a07dd048700bbcd5c7bef4206300b5e272f5e0723b200b9174916843d52a00b138cfce24d06b700af742fef12c670b00a5d1479585bc00d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨737,96550,0xbd79f00439aae9e00b923074225a623200bbe8782c7c8a6f500b76993372ca1d5b00bb101ceb537419100b562f70d9dbef1b00b7ef0569eccfa1f00b1f1815bd95636900b51ad8070df053c00abf637c5d2a329800ab603957691ed4000a176da226fdf344⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨396,116659,0xb3495844359042a00b3568bfd4789bbe00b35f37b1d98738f00af2d54be4639b0b00af670d79d6f8ece00af87f10e7eadc4244a59dd4be1079b9e00a91412d8a6b003900a977a643806caa700bd7664604c8008500b7bc781363e441100bb8f4df186f5c3a00b5c51f300c6af9700b968d292f2f188c00b3651ff711d4bc400b7050a04615261b00af9ccfd2137d64100b1bd06fbda3f05100a9b4973928679e000a7bcf08d33f27b1009dd2409c263e949⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨304,114177,0xaf4f11340cd89a800af5bb83ea4579f40000000000000000000ab486bc721b4f9700ab871561222ad9f0000000000000000000a32d8268aa951f900a554daaf6c5c3c600b962be120f6255000b3a5264c74fe0d100b7828087cc0df8900b1b7193d7cffa7500b566e329af85d8900af648f9555f44c700b30ff65c4d9240d00abb0f659cfba54f00af061217a27610f00a5f93ee613c741400a5017d5a6a1a910009b0cbafd289f1e2⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨326,112699,0xab67137700682ee000000000000000000000000000000000000a7885df0853a2e80000000000000000000000000000000000009fcfd913304beb600b56120547363b1c00afa28dd30cad94f00b3866b5f9a8af8000adbbcb013cc460d00b172412eecaf8e000ab71618fa355d3800af208d38e45a92a00a7c610322adfcf500ab220365087594f00a1dad3d42e83e0f00a11e1bafec9fe0a0095faf64630d263a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨356,111968,0xb16d3eb7865bc3a00abaec3d115aee6000af9642949b4ee6100a9cb8bffab81de000ad82f0eb3ef9d9d00a77efb665c3f93500ab2ab269b01f24e00a3c005ba812a91a00a71caea2509b16d009d5e76d04a2e5cd009d10fc16e2b8c8700918adced697971e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨321,112593,0xa36558465d37b6500a372e5a4efbfc5d00a37bcc3a155a88a009f4c3e4f8cdf50b009f8b98b77ad23fb009fafb1be40ec4934495c0da077cf13d100992d9fed2dade1000999a1d0542b4b0300ad801aa5731ebc100a7c01ea04f95f8900aba768e4f038b6300a5d868e53e2dccd00a98bbb44fc3f1b000a381dc9c261ae1a00a72592694f1d5a2009fc699c4675101200a1f6a33b0585f480099dc8262a0b6cd20097ee2b828c352eb008dffb64fe5eacd9⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨273,113370,0x9f74492a3a70021009f81b82a45b3dac00000000000000000009b6c44210bd28b5009bb129de9d696440000000000000000000934e952aa82b433009576f827a813fad00a98e0a34453ccbb00a3cb79d9e20397300a7b47289eb76b3c00a1e264fb32534ca00a5983bbd703df05009f8b193c573936500a336086e8125a7b009bdf34875f5c25f009f28f7048b3b02f0097151de440681af00952686b39a8e26c008b2a8dd75d9a2ab⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨296,113389,0x9b93b7548bbb7df00000000000000000000000000000000000097b57d139eb64eb00000000000000000000000000000000000091032cb3614e4e800a59e89b77fec474009fdb5e6934629c500a3c766e117790cc009df4fa3108f01fc00a1ad5c64d1c8768009b9eeaf874d7272009f4bdfc9422d0aa0097f97c1c253dedc009b4a2ec4861d83100930683af466f074009149970266bad5d00871bd7e1e75baed⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113358,0xa1b68c46ea14df8009bf368d271db2ca009fe1cba95d24617009b072b8a233d22b009dc57ee2e7f02210097b1e1a6de36671009b59d172e1cb16d0093f617a6607d214009746130d02ec22a008d891889601ea33008d2f797e96c5a010081a5dbe1bba77c3⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114008,0x939c8f2ad218d490093ab4208f6a75340093b5112f0be6f1a008f858e663d99184008fca0926dbc76b2008ff0bfa5fdddf520087198e31f24cd6300896f4383d85d71d0089e0bcb7636cec5009dcddf5366096410099065cbaf0b5167009bf6ee1613d525500971142ce1fc5e5b0099d16a72ee637c70093bb902527995400097566dad96d9c9500910489f4f3982c90093262c99bb5d291008b145a84f77345600890def7149c3142007f2796eedaa9c89⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114351,0x8fb220981bbdddb008fc10b86793289400000000000000000008bb218163f196d8008bfe77b001af6cf0000000000000000000839bbc0513ac9ac0085d4440783811520099da2c3e165209900950d0083117f6f3009901eb5b2fc17d80093185b3e6bab5490095e05e4b782643f008fcb50e8fe13c9300936c52472c9b236008d1853fc01a30cd008f60b2c99f8118800874d536362f8ac6008551c394b6ee06e007b667250abaa166⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113781,0x8bd1037a93a466700000000000000000000000000000000000087fc0f0fad6e20a00000000000000000000000000000000000081071ee64631b8a0095e2a2a0c689c12009111f6b6d7d2d5e00950805aaa59f37d008f1fb1ca801b38a0091f1409f70d4174008bdd70b5c10742d008f80af5d99ac9c600892448b8b4570fb008b809a1c15f79c800832eada79697efc007feacbd9c6774d3007161ef1d528e317⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113383,0x91e8398a8d5be9b008d15368642fb20000910ba546b2da435008b2394c4d1ddd60008df70aa5d1093700087dfe862d758328008b7dd79dd9a58e0008511fb37485f21d00875e60d23c3285f007d3c00973a03d09007718ef151076ccf00692ef6b546282c1⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114313,0x8396f99b15ec7d40083ad29f05e615190083b9ba29781c0d7007f41ba793753f63007f9f13dc7bacde8007fcd08fe4a34c6000738bf8ec027dd660077dedb857257f5100794784817aedc11008de93e57b6d0bdc008914cf9b74bccfc008d089394447db7f00871dda1442b88e00089e168f9b7b7e7c0083c249a191a5ea7008754bb33f926b31007fea11a3103b96e0081fdb5b81d0dcbc00797b985c98716ea006d328e3a4cc97f500000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,115938,0x7f7cecb79f9f874007f8ff8063802eba00000000000000000007b2b373bb97583c007b84ce7f2655f0700000000000000000006f2a435e9d119f60073edc86c12fbfaa0089d6211bae39d400085086231a868b150087f4c99751b73ed00830c731bc9f727d0085bfa28873e2452007f9c97db1e07b9c00833b8d834701641007bbc062a9aed279007f036a8d08b5aa00075878a2e8ad00440000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116971,0x7b6a62f07940f18000000000000000000000000000000000000773a76a11ca4b0e0000000000000000000000000000000000006b338f458d30ff10085b6dab0ef17c1e007febb1e6750aae00083cf89dd863037d007def047d3f79f5000819b40c13d6397b007b78ba5fb7f140b007f221916fb3600c00778b2ac4d9322280079f0589d1e6b777007127272eef6d9940000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117702,0x8192bb0c1195edb007bc1ffe4ec3b340007fa63b5840a7cf10079c113cd194b9ee007d71c1c212914df00774e77f47f67dd70079f9c1b4437a1c10073395e23160dc0900758a754c5b4b35900676fae35b16baf90000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 11559502896909426087656466872140690245126751299719820704375480

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N35
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
