import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K2N38

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,38,32⟩
def factors := Factors.ofNum 4960 8580 5543

private def p32 : Recipe := ⟨0,65537,0xd150d5dcbf0995a00d10d77e3cc07aaf00d350d5dcbf0995a00d30d77e3cc07aaf00d550d5dcbf0995a00d50d77e3cc07aaf00d750d5dcbf0995a00d70d77e3cc07aaf00d950d5dcbf0995a00d90d77e3cc07aaf00db50d5dcbf0995a00d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨306,65538,0xd78fadaad56116500d790decd01c6ccf00d791a734296b66300d7c6d436cba05e800d7d05ae6d76c99200d7d5c86ec50c86700d728cd814eaf0ca00d775a5ebb4762c400d79f5b2581e4a0e00db0397af4507d6600d5f542a77279ac900db4eed97265000500d7424d7a7ba2e9b00dba7249486205ba00d7922fbca85849700dd016583d50c39a00d7d93a2de170bdf00dd1ca312dde40c100d7b8e1b293436b300dba6d5ff3a744ad00d10b1ca62ad2fe000d79007f7a5dc12100d7913919d241c8c00d7920180f9e661f00d7c744b58f6eff700d7d0cb659b3b3a200d7d638ed88db27600d7295058578fd9500d77628c2bd56f8c00d79fddfc8ac56d900d92912021bf3fba00d5f5ac2fa92a3db00d97f8f5c02081eb00d7429349567d8b900d9e4fbed41be3b400d7928a0978d345500db272cbc01f89d200d7d9aaaca53f5ee00db44881c460adaf00d7b964899c2437d00d9bed73f153f58600d10f36ca233668b⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨433,65538,0xd79447aa620e60300d796b449f795ab10000000000000000000d73c1f53005745b00d746d3b53ebc3b50000000000000000000d343fada224510000d3e79df2a2c240800dbd0caa1e27936700d7a570bb776a28c00dbe086eb194f70e00d7af7dbd15e0ccd00dbd746a58106d9a00d7985c649d85b6f00dba42e06efff29b00d74db500390144400db218dfdfd9307600d52e8e37906a89f00d532e62c68c19c200cd1f74165b2b47b0000000000000000000d794e61ce863ccd00d797534222b1b920000000000000000000d73c5ecab5b6efa00d747156e27ffd380000000000000000000d34133e0aefee1700d3e4ff4639b76e600db0d84e34c4e50600d7a6296bf35899600db17324fa63bace00d7b0383f0a8193b00db12681daa0a50a00d798fbb7d59126a00d9ead064f00ab4e00d74df82767ef6b600d951fd86a8bdec500d52d4b366a8756100d3554c67d5d00a400cbb59afe2405c61⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨266,71599,0xd5d61fa035284e0000000000000000000000000000000000000d51a61dfa2aeb44000000000000000000000000000000000000cfe651f9cde910900db98ab1c6fbdd8e00d7618975a49661300db6aebda8e0cd0400d73444e3e7550a700db28807eefd0f1e00d5d9ca2cc4e7a6f00d9a68231ee231d800d526441f082a19f00d7b090a0f8fbdc500d16e02b8267e28e00d14eacabe26dd2100c7a68409ad1ef1d000000000000000000000000000000000000d5d561dce7169fb000000000000000000000000000000000000d51828562e54e01000000000000000000000000000000000000cfc90c4b57c67b400d9de66fa2a71ce400d7620860ee9a4b700d9aa5789eef360d00d7346da7a51a29900d95d7392ea2101200d5d90dc3898239d00d7f457b423ff6ee00d5240d0210cf01f00d700b4fcdb0270900d15f3399f366af600cf7b2ce27944aca00c76757af4167248⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨377,78980,0xd9116c87577f33800d581f643eb2faa000d7b7bea0172ecfa00d52c82127e52eda00d73e6ed841a1ddc00d38d51537b18a4300d58941bbd15c85400d194c28b3d6af5000d3496ecf9ec791a00cd4de6c99520a1a00cb4816f00c54e4500c332d66a4b3554c⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨439,84715,0xd105bbf63b3ccaf00d10cc394235b61400d1116183f9285ac00cd7dcc870f5375600cdb708d56816a5700cdd7a5848841e604ac5876e24d3beb8900c919a10df04fd2000c980fd9e4e724ac00d79159ed07c994100d345e272666f4b900d72900d88220edb00d1d3965606d97c500d583b7b96dc325200d11486c2dcffadc00d3a1b39e3d74ead00cdec574b12ae9e400d11d998fad9fdeb00c9c03fb427ed7ad00c7b4f71a3185d5f00bf4e9327943a47d00d105e4299c6d2fb00d10cebc7848bc5e00d11189b75a58bf600cd7e207ea398a8200cdb75cccfc5bd8400cdd7f97c1c8718d4ac589f50523465c100c91a0852265781300c98164e28479f9f00d5db58cd98f90d400d3460c46966d80000d561b05a8fd5fe400d1d3d40626fed1900d3cfdbd9b63e1fe00d114aef63e3012700d1f80efebafc27000cdecab42a6f3d1000cf5e87de835abfe00c9c0a6f85df52a000c706e7103a82fb500bf4fb9f5c00845f⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨542,88801,0xcd51db495ec584900cd5a97482c8109d0000000000000000000c9e963238a3016700cb17169dd5134740000000000000000000c327444f034065b00c55e5e1e859c57b00d522a63a7c0fe9d00cfcf4470f9204a600d39a08811df2f2100cf3c17c6fd337d900d1fc434d25980c400cd60a8ca16b6f2f00d1070fc4d85902400cb2df67a0fcf49e00cd6d37252851ff000c70409f2d597ecd00c3fcedab4be64d300bb7546c58ca512d0000000000000000000cd5226b505c9c0400cd5ae3a1d04b16b0000000000000000000c9e99e7ae8f317a00cb1737a72c3ffa30000000000000000000c325c3d9122809700c55db4f6383a99700d35960d9d504e2800cfcfba8782b87b800d1ea0a615f2d8a600cf3c6548b4eba3b00d130f7707b1657200cd60f5c5de24bd900cf3de923c79089700cb2e19a62d8cd0500cbbdf74788739b600c703bf1a6a23b4200c3372966179119700bb70e43e643a1d9⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨583,91078,0xc9a9db81336e684000000000000000000000000000000000000c73e345b18bbb3d000000000000000000000000000000000000bfdc4f5796c053100d17ecf7549b409000cd2df985c58f75000d107585aac31baa00cb9197307fe659400cf3dc1171c89b8d00c9b2a665c45125500cd4000c92c0a1df00c76358b5c07af7400c9aa567612d0a7e00c1eeb9ba2bccda100c11c499c2f3b3dd00b7699895419507d000000000000000000000000000000000000c9aa1935ed60452000000000000000000000000000000000000c73dfdfc63deaa7000000000000000000000000000000000000bfd73034272270300cfc7b4e99db92f100cd2e57f41de6dc000cf3b4f778be741500cb91ff7391a4c9400cd7defe8350446900c9b2e5a938b43c500cb833bd989f5ae700c76326441654f5300c904884b009947c00c1ec1ff419aa5b800bf5e1605340bb0b00b75a8bf4da69b48⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨628,92662,0xcd1c9a4164698aa00c9767600a8013e700cb8275d896d31d200c7e722fb722975f00c9c76b8ba2539d000c5fba252c19fdb700c7b8d5b09ba687a00c37b4a5f62f44ff00c50b6a5c2f8c90600bd6c7cdaf23045b00bb59a8ddc3f9d2d00b300b0ffdd2512c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨442,94615,0xc300b5de3fae16600c309b1275cff13700c30f97423f8bf7a00bf2236e0c49ac4800bf57d930f90f60a00bf766889580638e4ab5ed2bf060ba8f200b93f65fc94f6e8400b9b03a674d7744e00cb1b494d449c92c00c5b7f4262efdd5000c9748bb736b0a3700c515b0d220e727800c7a3733dd9e22ff00c3139c154dc61e000c5787921b1ccaba00bf89ccf3699a30400c185168cda8387300b9f547e834534ef00b7e63b6b8df290a00af5bab5cc254c5900c3054143e298b0500c30e3c8cffe9ad900c31422a7e27691c00bf29e8de209906e00bf5f8b2e550da3000bf7e1a86b4047b54ab71dab8f7911fa800b94be5d0d4bd32300b9bcba3b8d3d8eb00cd4d5327e2931ac00c5be3efbe525fad00cbb659c4fb61a6a00c519c54c458c54e00c9ed8a40eeb69c000c318277af0b0b8100c7baf8c71d6c8a900bf917ef0c59872900c3c9d0a08bbc72b00bb00e3de3a0ccc600bb1e0f1d3ab6a0800af77261bde52898⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨764,96270,0xbf16a267820c68800bf1fff46e16ae4a0000000000000000000bb475bcef35055000bb82673718d03a90000000000000000000b3719aa52d1f13b00b597126afc326f200c73b9acfcd1dc4500c1e69a28ec6ffa700c598142a3f9b53600c12dd507bf5299400c3c47fd98c24e2f00bf2686c1cf1c2bc00c198254ea5bd13d00bba9d61b5b4a71f00bdd2f3f7633611300b7294ad3938dd5200b52394219851f0100ab9f02d643a257b0000000000000000000bf2150fae2576d700bf2ac8c18b857910000000000000000000bb59d973c0f770c00bb9582cb43c63000000000000000000000b3dfab384cdcab800b5bf308d620c43800c9735a1031a0de800c1f56dec4c04ed300c7e028fa16078b000c1378ee48fe231c00c70a36a760af03800bf316290bca56ab00c3e03d25a21391a00bbbd55e7d18a69a00c112b77f9ee223000b73e877dec78d6e00b75714f3e771a9200ad00c3139226bad⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨871,96844,0xbb369839a080e43000000000000000000000000000000000000b791c74cb10f9f2000000000000000000000000000000000000b1275caf1fe0ff200c3569de1d4ded9400bf07759cf84528700c1b923f23461e9000bd45d73bd35039d00bfe94a461f792b200bb3eb42af8f3b9100bdbe1d34ffb59c400b7ccd2c28aa0a3a00bb07ebd85fe683900b3227d8bf744e0c00b14b9213ff7c8f000a79735e1614f1bc000000000000000000000000000000000000bb4a56e9f3203f0000000000000000000000000000000000000b7b5a5f0a6fabc3000000000000000000000000000000000000b1839a34da81e0a00c593229510b096400bf14aacad16016300c50387e1d2494a100bd576c5aa10b8ad00c31fdbae592c2d200bb52a8a06fb28be00c10674f6da203c400b7f2139b117d9d700bd368a09001703200b34d6239c82c2ea00b386234977c557500a90fd5b909154f3⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1041,96954,0xc1b39e05b5aa44000bb31e8ca5e5e97f00c11810de90635e500b97c339f81c6e7600bf3595b30a768e000b7767f8b284a56600bd166918c336c3000b50a4a54339212600b939167db5fdf7e00af304fd56be12b400af7cef1c4b4f15500a3f2c04a846a9aa⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨610,112385,0xb53539c5ba0ad5d00b540fdc9805150900b548b7fe03ed0c500b134124e5086b6a00b16b49ae61c106800b18abfd33d913d44aa909534f0342cea00ab42d4dda54775a00abb4e7737cec02400bf33e8a4bcb4d1200b97aa30dbcd70d600bd555b6e680d60800b7921b5cad92d8600bb42e131f87106900b54dfbbaeb7bcdf00b7ee6ee8641cf3700b19eb6b234d50c300b3d11266d6396a000abfab7ad277356200ab1d42ca991ac9600a1332cf948f455f⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨304,110790,0xb14b7ce38897bc900b157208c7ff83090000000000000000000ad61bec004994dc00ad9f46db737292f0000000000000000000a5736d8c7bae76100a7912291cfea0a900bb38a5a2167b38300b57d4095d978b0d00b95fd7353081d5800b39bb93cdd6373200b7546ab7f514f0100b15f4103b9f0a7300b50ffe92b19ed9b00adc8589efb1708c00b11c89ea9d6707a00a927593b4b69c7400a73ea6b16dba803009d590224bb43307⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨329,109631,0xad741170071ea5e000000000000000000000000000000000000a9b4623f636a6ac000000000000000000000000000000000000a31cb59bcc4b3ea00b749262293c0bfb00b190428125064ae00b576f58b408c4ae00afb672fe3a3653200b37154c10f84e9600ad7dea0f51f5a3200b12da66f5356f8e00a9f28e78e4e534d00ad42eb8fd61c2e600a51962e8b928fe100a36265f1bb01d85009947b78be26b705⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨360,109166,0xb366393de5a5af000adb0fa583e3830f00b1996c2a0dd7a4d00abdba800f57692000af9339f9e96a8c700a99c7dd3e4cc94400ad43e7fa45f0c6b00a5fcf6f4b320d2f00a9445bf2314f2fa009fafa985e7d7c45009f5753e57dce89500950d56f036b1f7a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨328,110072,0xa58f02bdee66dc200a59d9b6ec9a207900a5a731959d6751100a18469a8c5831fe00a1cc622cfcfddab00a1f56436bf7ca454a991f789e78092be009b774b33356ff93009bfceaf79aba3c500af898fe3c31d67b00a9d5f804112062700adbc6c722be72d100a7fc75fff4f591800ababc3f1051792b00a5adb994df0c78800a948b134de0b7b200a307b4f23a7e46f00a5277ec4490d393009d275933e47efd7009b41d82742305fb009155cf469a04404⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨285,111124,0xa1ab08fdec7a44600a1b9d4a229ebaf800000000000000000009db47ee77748eb1009f01d28aef44550000000000000000000095afec16d2c76270097d728692178bc800aba703208c8074600a5f32b44434815100a9d9c297ba2ae5e00a50c07d353e651e00a7c68de024515b300a1c427b53fde79400a563c065aff6482009f1c40fc588414b00a1633c02fa6325300995a55a2e4eda6d0097805dd95bb697e008d912466b55ba39⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨306,111370,0x9dd9e73681e97a30000000000000000000000000000000000009b0ab6126a5db6700000000000000000000000000000000000093511885bce56ec00a7c6708e632c6e900a30a0d5aa1a0b0400a5fccfd9c717d1000a11e1c489b4a23a00a3eab550e279698009de6822a877395c00a1857d53a240131009b323a09e6714d2009d912359d5f907800954cde951cd36ed0093b37a9eae7c0c50089836bcf18329e8⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨334,111514,0xa3edf2c54ab3266009f1eea5831e857000a314116124a0762009d33fda256546b800a1093b222bf1b24009b03fd51ee7c522009d9e55aacee05580097368bb55d4c00c00999312cad794da2009101be536d6a116008fa9f2c89bd77820085417ae8d0fc262⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨300,112560,0x95f39d815fed4a800970301f430898020097090cc85ae0be00091db503b8c93d2f00931991de7f54a4900933297443ab15954a895f3eba4c494f3008bc44bc0dfedd7b008d31ef2c444918700a10d1f0035a453f009b34f09d62802e5009f2912075e8d5b10099468f2c693b221009d172583b598a8b00970d2aa070a13470099a28d14a32047700934277e6ea9813f00957042d68fb4e6c008d62c39fcacb149008b92a5d8e76016000819fc87fa1be687⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨257,113517,0x930b02d21ced01c0093144c28f95594b00000000000000000008f0bf213f2e1914008f3c4ac0d13d6f00000000000000000000870aaf2aabdd37f00891e2271f86c2c3009d1f03cdd32216c009745f2db4f7e6ad009b3aac9b75ca24a0095569ad4f4d087e0099277adccd080db00931ac744d0d09820095c4f4dae6f4873008f5c948ab289e5f0091bc252097b50310089a2c958549c4650087e59fe5616cbd9007debaa6fda512be⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨279,113591,0x8f28aa90705f5990000000000000000000000000000000000008b48ae448ad461d00000000000000000000000000000000000083a1f2ae6fad368009932d5045851f0a00935a371cf6e2e09009750e2963dc04ac00916d1ca1e96f5ce00953eae941c869d4008f308fde1c2723e0091f0bb2e103091f008b7905b0ccf0305008df7bc3f489800b00859680970b1c65a0085147bd197b80820079df25c409f86c2⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113579,0x954cccd0cf99c21008f7507d92ac38fa00936d55a13e6d081008d894f0eda13081009158e577457f0f1008b466c0b1c6122b008f0914922b753cb0087808d2014f17ef0089fd8437c9556ca0081406c35d90aa12008104c5448aea807007577bf14055fd46⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114241,0x873ee7c9afa3834008749f6b4cb3bcbf00875157eb391a40f008333ed77c51520f0083686039ec300d600838606a6770b9610079df77539119b6e007d307b2f5ea81b2007d8cf9f2bb25600009167585dc2ee5d4008b91d1b36b29ce8008f86fb49f797ab00089a2b8d9b2cb800008d6b01a268617d80087563b03bd14494008b0d9cac33f5310008398a8dcd95fc580085dc50be3b3a02d007dc7a418487ec97007be30d9e5fb1ea600730996dbdfb1934⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114576,0x835834bbf386eb90083639ea1c1d52d100000000000000000007f60ea5058a89a1007f9c23a06a08cc900000000000000000007766c97584a363f00798abde6b097c7a008d7a3a533d0a5ae0087a6678628ff24e008b9b2eb64b4c9110085b881bb31e816600898037d8afe76ee00836b791d5af7a850087261acf3bee682007fc3097b631cace0083239b4645fd375007b16b05108900a90079332c57a4c8232006f465624596cdef⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113987,0x7f79064bbffd82b0000000000000000000000000000000000007ba4d2c3f7587c200000000000000000000000000000000000073d13f4e744503600898a2a017f5559a0083b87939afb096f0087aefa29eb150a60081ced726ef0cd4a008597286e7e9f204007f82b5f89d87b6700833d95d269c2a23007be0ef006cc066f007f437606e87180b007701b1381e9786f0073ca82070129d5e006568ee0a4e801cc⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113614,0x859756761f473a7007fc74556a9036590083be29c48542676007ddef02ae427ae20081a44a89821cf97007b8c69d190669eb007f412df98562f020077cbaa3884a83d5007b2b38d1cbe46f0007118a03c9a1efef006b225b2ff3df8ea005d4da1b55e09a23⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114612,0x7756bff95d9dc22007769140ad0522fa00777374b4da0f1e50073133446d54c21c00736182e2059a0620073881033f786d42006760e0207c8cda9006ba98ebc46bbeba006d23018ff58edc00081a0610640c3cc5007bcf9fde07c327a007fc193b3cc48d2c0079de76ef1eab665007d999f94a00c16000777a86e74f25714007b239fbd8329c040073a06b29fa6833f0075bcc89b5237903006d5140eb909a3300061581ab7cb5cfcf00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116327,0x7345ac1a0ee5f15007355932bbfeb16900000000000000000006f04868335651e7006f501fe1501503a00000000000000000006309cd0029d75bc0067b6d25865da81d007d9737afb2f01180077c28a412dd1fdc007bb0a9f5a384a2d0075c8be62c79b746007982e14760749e80073601eaff8583d8007711ecd9ed0f69e006f7eb9ade296e390071c9b2cba99ce7500695be42021009010000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117426,0x6f3a067072317b00000000000000000000000000000000000006b14cb52d32e1f20000000000000000000000000000000000005f1215e0fc9871a00798229dc5e8edde0073a983859f412630077969e2879fd4010071ab7540f79b478007568a33856dd6ad006f4622c37a317b30071fe757bf9f66a8006b59519ae86c088006db959026e3a5820065064cf4d6e66210000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118208,0x75678f984b3201c006f8b0f13203c1fa0073779c73b5c55fe006d89290d7900aa20071488c290d32b68006b254357d7c76df006dc21bb1dde4570006715494c40c3fde0069607a749dc2fe5005b47a9b284e0e750000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 190269043368867875708786669818225431044614845654884177382692

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K2N38
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
