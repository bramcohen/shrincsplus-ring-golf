import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N68

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,68,28⟩
def factors := Factors.ofNum 4261 5115 4417

private def p28 : Recipe := ⟨0,65537,0xcf919c87328b6d800cf414a05c20924700d1919c87328b6d800d1414a05c20924700d3919c87328b6d800d3414a05c20924700d5919c87328b6d800d5414a05c20924700d7919c87328b6d800d7414a05c20924700d9919c87328b6d800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨36,65538,0xd713b627ea6e2a600d7146c0ffb0d43a00d714e3888dc315300d75323066dcf3c900d758d0dbafeb73300d75c0d3b7d94a3000d73032678a92d6200d75e0230d11850500d776df75bccb64b00d94e69148cfa67600d5442c916555ea100d9b8dc80bd439e400d5aaff5c22da10800db2053355ae4f3600d71534ed9e5a26800db73e2fbaae7b5000d75e1ae3936deb900dbcc4ca18c77ea100d786170ec23a0e900dbbc768ebb069e800d1bde0dceac177600d710436c472199e00d710f95457c0b3100d71170ccea7684900d74e9d6caeb78c900d7544b41f0d3c3300d75787a1be7cf3000d72a5fa7b75d2ed00d7582f70fde2a9000d7710cb5e995bd700d5c7db21791bf1000d54048816b7e8c100d72c8a621e4eed900d5a5cc5ebec533e00d7891a83de4f6b200d711c231fb0d96000d7faa459a2f637c00d7599549d4563b900d93787193cf2dbc00d780444eef0467400d918e317070152700d183aa0a9ffa236⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨57,65538,0xd7541b98a2c42f100d755c4ff3100bd90000000000000000000d722549b47ab8d000d72a1324292b6bf0000000000000000000d3aa5630bb42c3800d5198b1cd26226100db61cec2ae73ba900d743c826d160e1000db7aa26413d109d00d757fd3da6bd55900db84769f4a9e53000d756e794bf0c10f00db708e391d6899a00d72f0a81c4a153a00db1a8301a0a3df400d5488f69beb290d00d724a53867d20e500cf83b33f67cfb500000000000000000000d749a94e64a468300d74b4d9a82157a80000000000000000000d71684d33dd97ed00d71e2c2893cae550000000000000000000d3756182d6ff0a400d3fc565ea9e02ae00d7e849350d38a5d00d73b7d2a42bc8fa00d905ab1a9b3730e00d74ea6aca88a1a500d90ce9f437a6e3f00d74c6cb5fe6777100d7ff8e6939fd82100d72314cd298716b00d78794e6c055caf00d52ca2f9bea3d8d00d384dab4341d31400cd898675e7cb5ee⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨45,69846,0xd5d35ddf3a4e39d000000000000000000000000000000000000d5387e2e52b664e000000000000000000000000000000000000d1a2513c458f83a00db6d6694bc8fc8600d73f3ed50eb6f4000db4fc2539bfc08900d720ebf6eec812400db1fa7c92672f5c00d5d6603c0f1553500d9b8d236870247300d542a86de31d26f00d905a8e5f5dfb2700d30bd2e00f807e600d3c90bdb8c6526100cb854782325a6f3000000000000000000000000000000000000d5b18900f759899000000000000000000000000000000000000d516a68b9d9e004000000000000000000000000000000000000d12fd19ff709b5900d7fd02eaf1fcc0a00d72f505e7632e2200d7d51b8b1f9ba4000d7105c27227658400d792fb9b77f370d00d5b475494745b7300d735e3ede009a9400d5207b8cd33e33900d56fbdda3feb6f300d19f2552c0ef40d00d1316b7a793290000c9a42448d7f8a50⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨171,77141,0xd74ec4fabf8c44200d56ee4ce5e0022300d7184d74796bbbb00d526849577276b300d5af061415c860200d398d4df6f4606a00d524ae0aea5ed5a00d1c59907702090a00d328adb9aa37e9600cdec8175f3813c500cd5a743622ee1e500c5c9a41993be811⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨389,82513,0xd1336d3a393ee4500d13aa8fecb338ed00d13f692ef67962a00cf0119434b42d7000cf212b616444d0300cf337164b71062400c7860efff03fda200c9dbedd2a356ef200cb3a319daaeedd900d7a5889433937d100d359b438007015d00d741dd6f9387e1800d300f405bd1d35e00d5b8319b9cd84b200d142a5c3a8f1add00d3febb025d1bf8d00cf3f09e488b109c00d198469e23178da00cb68d8c706dfa0d00cb2293fa4118ea200c1cfe04c8b0aa5700d1312ea4884e7e800d1386a691a4328f00d13d2a994588fce00cdfd26fd90ddf9800cf1ea59ce170f5f00cf30eba0343c88000c776f581b8c98fe00c9d46113879bca000cb366b3e1d114b000d529130d4ac42dc00d35780689312fc500d3c7db127ec183300d1fe96df788bcda00d338ebae64fa02f00d140672df80148100d16d7df9a5e3e3100cf3c842005dd2f700cf270664f940c1100cb65126779020e400c78b9b0904c05cb00c1bdba5923ef5da⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨446,86165,0xcdc48051c9e7be500cdce5eb54fd52750000000000000000000cb7879f5da81d0c00cba27b53caa28b90000000000000000000c5513be69b139bb00c74aa4b58139ed400d556f99fbe3412600d1149ada4b1467000d3f5967691335c100cf892b0a3f0f7c900d347a7d31355ea200cdd536eea643b8500d16e535cb0c583100cbbe4feae2f480500cf21dd7ae788e5a00c7cd8274a35bc2f00c752b818743694200bf23cf5b57a6f480000000000000000000cdbcf8eb760398400cdc6ca057412d5a0000000000000000000cb6fab7e65e891f00cb997916d5068a10000000000000000000c5349871ac0828b00c73b29523c096cf00d1e4e1897fbc13e00d110dd1e1bb9ea000d16455619fc441700cf838e84bae6e6a00cfd31c2932c90b400cdcd993159d687200cf0691c41d8b07e00cbb52cd3ba9104c00cba227dbef8501300c7bd50e5d78c63600c3d74f9b3f3091400bde624de68c2180⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨483,88270,0xcb41f2fce4ffeba000000000000000000000000000000000000c90fc7d5f4cc758000000000000000000000000000000000000c329546374b4afd00d1feaf1bab8ad7900cd98118f3f57cc200d16cbc8d001bed100cd1b009820b59d300cfcfef94aca505900cb47794ec3bc76100cdf68ef65ab2bf600c9286f8ce73421300cb78e6e8082334300c3ffed128f67d5000c3a89942768cef500bb3f6e8b8a0920c000000000000000000000000000000000000cb385f304f3bafb000000000000000000000000000000000000c90475d4c47a26a000000000000000000000000000000000000c305b1c80cd334800cf6994e0ac6a0b300cd8eb6716f7053b00cf03909c025896a00cd13ee4c591c05300cd4b4354e9ee29900cb3dd3afb9a45a400cb68dfe8dccd3d900c91cd19d72d77e000c91078459bdecd400c3d84799c398cf700c128cadd3315bbd00b9fa5d6a5722cb8⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨420,89960,0xcbfde6cdb1ec4fc00cb131295d90db5400cb66ef75943cda800c97386ff8de4cb400c9bd578a607d59300c79abbdef17bb7600c7cfd9a627439ed00c5522aa8e1e19f800c540754a4edc3b100bfaaaaca496bee400bd63b1f8e2b559f00b5c1e375a7aab7d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,91982,0xc3d312bb273755b00c3e19b7fed3b8b400c3eb2731b303bb300c12bed2eb91eba500c15bbecfd10ad5e00c176fdecd57bc4586b9683afecfe264400bb9cade68eb6a3900bd1060e9da0510000cbca54c9313f12700c768048be805b0e00cb376315cbc858200c5d7a2098e53bf100c96fa2717dd42de00c3f1a81118a750400c7622cc4d9dd08300c1884814fa81a6a00c3a801d66d59b4e00bd38cb80ef1141800bb8db6d37f71e4600b352294bcf7953200c3dd26f9020c68a00c3ebafbdc8109e400c3f53b6f8dd8ce200c13513ed601161700c164e58e77fd7d000c18024ab7c6e6b686b99e8edf4a48b7700bbaf03eb8ea649000bd198bec59fce2b00cddc4a6bb37513200c76e9665a052c7900cd4396afbe6c8a100c5e058a7cd8c35000cb7e0a47004a66800c3fbbc4ef37c63400c9700d95f08679600c1916ed3a1744dc00c5b89f28dc52a0c00bd41f6836f0914200bd9d4c65790852e00b36e2e3cbd2f8d1⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,93543,0xc11bedeb5c145e300c1241a2ad52c4d10000000000000000000bd80a31711293ac00bdb894c2d2b05db0000000000000000000b73754639e8024200b924aea4aacb8a400c91c26919bfc11900c3bb54effbdf9e900c77c1135b02b46c00c31dd7edd7acef600c5bb1a6e294753500c129cac223e0be500c3ae5f22019a8e100bdddd56b0d3da2500c119af849d5fcf000b99616d8be5d64400b91a4337c0d7dac00afbb1c684e9b3ab0000000000000000000c12956b0adddcd300c131a0c5a49979c0000000000000000000bd9a5730e2bb74100bdd304ae4c2f69b0000000000000000000b77ad5d5d487e3100b946786eb9a5f3c00cb2748f480a0ca000c3cc5fe5c6199bc00c98af5c252ba78d00c32960374f6dc2c00c7cc774f4a5566e00c13765b0525c83600c5bf3c4c4ebaa4600bdf8bc856bca55f00c324b92d47aa78100b9b99b117dce5b400bb2552aa081e50000b1196514a49ddc1⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨705,93930,0xbd627f39a2451b0000000000000000000000000000000000000bb05eef59128675000000000000000000000000000000000000b50f7dbc45d792600c558a5b319729f900c10c650541bdc1f00c3cbfc0c9e6a10f00bf59d4b8cbe2bf200c30cdc5aba1547700bd6a37837df9c2e00c1082db7b8c500800bb23ccbe585319d00bd61fa6e138e46c00b5c76dcaf7dd8bf00b564b8d108043e700abf818a65488dd3000000000000000000000000000000000000bd7ea12ea840f6f000000000000000000000000000000000000bb223d0081f4394000000000000000000000000000000000000b558bc797028d1800c76626f14609e5300c11d5d69c1f353d00c5de0244fcff28e00bf714eb0fca7c7300c517655d282fece00bd869b67a91800e00c31287c253ba78b00bb4105958e43fa200bf6fd94633c272000b70b89ceafd1b5000b772b32ef8dca8f00ad5ae9a0796eba4⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨785,93908,0xc3b24a560945e0700bd646a802ab07cf00c321d2b139cac6300bbced41cbaf481000c152353d85aebed00b9ea8fb2b37edc200bf48bb60c23d3d700b78b122cce0466e00bba6af5930aa6c600b327965ed9a984000b3a2ee1b69b66a500a97fb39967d629c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨479,98740,0xb743f73de52642400b74dbcaeb7d0abb00b754278ea51461a00b3a299d4f203be300b3df0ed4ef0589a00b500c0b5252cb0486ad38111e43659d200af36a8d8462a8f700af95d8bfe85e23c00bf9a2eed14ab02f00bb190ded26b83dc00bf045e10c99a6ce00b95892a8bde124e00bd216630c48ec1900b75886d634fd56e00bb0c2bb551517c000b50baeaf9e4a29d00b74b18208eca68300afd01a1c359850600af742b80b736af700a71f80cbcaa60a9⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨325,99605,0xb3a2e8271687aa100b3ae204baf042960000000000000000000b11e69ac34cfd6600b1435b7102ae31f0000000000000000000a9f411520340ed800abbb684bdea1e9000bd096377507f4f800b76632ea49bd93b00bb4e97b1de36cf400b5b4cf7d7d65c0700b973cb1a32b238b00b3b5eef5be641f500b75eb65837671b900b15be89b7e9c22d00b3cf38de930f51000ad30aef7ac61d6200abf5def538bf76a00a36c7fdb63b77d7⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨377,99732,0xb11609d00ca3c15000000000000000000000000000000000000ad964f3014d9f0d000000000000000000000000000000000000a7afe5d8303f08800b95850f24eb969000b3ccda005c7ef7700b7b2305197b073e00b319682d730166900b5e4351f6179c8500b11b910f43b805d00b3cb40b68883b6800adbf677ea24fe2700b12eb6e2434ab6d00a95c9aec9340d9d00a9405c9da1c06dd009fa4278145fb174⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨451,100078,0xb5c4a24f330b01700b12bc036559de4500b51c14232011cc200af6c177d413b54600b33a0d1754729c100ad6a380d62b3d2c00b1235dade0d50a600ab109e70489cdb000ad6a70bf0ad1e5c00a569e2a698b611400a577e97a03e1daa009bb7ee23a68e98a⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨316,101318,0xa9a68c9ebe9199800a9b35de67b85f9200a9bbc8f389e6adb00a70504f1ce1dbca00a72b91bf0c3ee0300a74188dad8a3450869f67a475605432600a16e386f5edc39400a1de3e9fa45936d00b329b0e45f7c1ac00ad8413a0320d1fa00b17011bc8b0e9c400abcf305c0d3899200af8db19ae7a26fb00a9c1852c52a973400ad6434a4e0dd8d100a74f7913f40402e00a9a1c0ae115dfcf00a31166f4f3626a600a1c54720181bf5b00994d1f1f500bad9⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨291,102293,0xa70ddb698c2a19900a715300a405f95f0000000000000000000a362500ae54b01300a390f4579647da200000000000000000009d3011b24317b0a009f0a697a18d8f3900af7c9c9349a16a600a9ea76b5256d3ec00add2ed554c3e15600a922c04cec8438000abf7893cbf72e4000a71a4a0ce46cf9800a9cb17b17a2c53b00a3aff6e7d918ce100a72332ed127e4dd009f6c2087970fa25009f3d4864b8ad7620095ba896fcc6334d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨350,102427,0xa3635b3a40e6ed50000000000000000000000000000000000009ff74f173cfc36c0000000000000000000000000000000000009b0b0b4c4c5b6b900abe7ecdccafc6c600a737fff3b4aeb2f00ab2b6e0b95cdcde00a572a4a25af4fca00a94483e9bc17a6400a36a851af67559100a72aca9ef11e36f00a11569034428f1f00a37ecf3f81801ca009ba8c0e0825c933009b9b255de0c9e59009304f83214d17ee⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102620,0xa93d6759bc14c2b00a3923201a348b8f00a784922c3bbc26700a1dc60a92b7d9d100a5a2e42426d2471009fce16d436a709800a37b6ebe64a06e4009d541649b89583c009fcf7fae9261af20097c39a65cbe8d660097e96359c87416f008f026e0e82183bc⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103311,0x9d10dfc9c6a6e9e009d18b389eef53c3009d1decbdc11ce9b0099537e3263a234f009981e0785003b1600999c193df10240a0091ce6bfbf890bd80093eb680ce103c8f009536e26d1806bdd00a598a254be99e6b00a102341e5759ebe00a3efb83dc957e23009f2e654fe5b91fc00a3074bf01b7c37c009d2162474f6db0a009fd124ccdad82cb0099ac93e48d59b3f009d105c9f7841a7f00956039b30484a540095173b559b69768008b8738830fe982a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103562,0x994f6b04bcabcab0099588d152b805fd000000000000000000095b289c39193b320095ec096e55bc0e100000000000000000008f2699524c0eaf5009133f1f9e2513a700a1f031f5296da31009d38b3c2dc244f400a12c30b5787058e009b6db3316eec44a009f3f99269dac12500995ecede825a9ff009d1fb816fbd0688009708d40626cf0d3009966d1309d2598e0091ac315f9021e54009103c8f866fd3900083aa1ca58ed5240⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103412,0x959238f70bdc1ec000000000000000000000000000000000000930e454f75d9d320000000000000000000000000000000000008b4a09f011ee672009f226f368f93d0b00996ddb8f924b6c1009d5ffc88b12988a0097acd285930618b009b775a83d8db52d00959adc9700160b20099512a08894023700932da71c57e4bb5009595b810b0c45b1008d7a64d9b89bf3a0089303439da99c1f007d3880890df8ee0⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103859,0x9b51bb1305590de0095a8a3f36f30c16009995fc1bdded4040093ec568c45e3d550097a88b16c3101950091c98b14948824e00956b08e62f13d12008f2e9c35f9a123b00917a02d1badde36008785000cb9ad40200812260e215c994f00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105896,0x8da1179f1b7a133008db63f3df177686008dc23995762716e00896a5c8cf83151e0089d17706e78f38b008b021cc2e29081a007de0aa35a421cf5008325e3f601080a200839254065ab6dbd009779aa585c582790091d7027baae18c30095ba0a0dc6f4a1a0091082434949eada0093b74ec4b760f48008dca62ed4e6e0150091551dbb56f3a25008b122568cf53a07008d164b0d14106850083d26f98b87e7cf0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108645,0x89935f9aedf9ff30089a64a09eb0803b00000000000000000008556d667e2cdd330085ba6063ee7c0e90000000000000000000796a0ea27606abc007f2f0cf8f4416fa0093873e373a68274008de2ac7480ccca40091bd32a75162553008d064d19575b91c008fab349c3a5ab410089b2d7ab87dc000008d43868414887020085f7bbfe918323300891e349fbcee405007fe0f96215f21cb0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110557,0x85874c58b5f9a9c000000000000000000000000000000000000816c1276d3447d30000000000000000000000000000000000007575578fddae3dd008f7f0d589ffba2e0089d50b5d6b45a94008dac5491138a0790087f48a99f7919f2008b9399f52a442a1008595fcec63f250f00892ea01c3651f960081c6494cf627882008513dd20fa57a19007b6a4a45834676e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111838,0x8b6a6d334df12f70085b9953dd77df85008990166548ee99b0083d06c5ab04b704008771cac944a720e00816e2434d427fd200850b30a3b78df45007d6c89db8eeb6f6007fb853c972caf7c0071be5263e23a2860000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 8808901163088698952465121773021271368271069013253409883077295253

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N68
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
